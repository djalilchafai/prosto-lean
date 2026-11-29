import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-! partiel-prosto-2025-2026.tex, "remarques en rapport avec les copies" (lines 319–329),
two mathematical remarks.

* Lines 321–326: equality in law of the coordinates of two random vectors does not imply
  equality in law of the vectors; striking counterexample `(ε_1,…,ε_n)` versus
  `(ε_1,…,ε_1)` for i.i.d. `ε_i ∼ 𝒩(0,1)` (the innovations of the Gaussian AR(1) exercise),
  `n ≥ 2`.  Lean `ε i` is the source `ε_{i+1}`.
* Lines 327–328: a (finite) sum of `L²` variables is in `L²`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProSto.Gaussian
noncomputable section

/-- Lines 321–326, for every model of i.i.d. standard Gaussian `ε_i` on a probability space
and every `n ≥ 2`: the vectors `X = (ε_1,…,ε_n)` and `X̃ = (ε_1,…,ε_1)` have the same
one-dimensional marginal laws but different laws. -/
theorem source_partiel2526_remark_marginals_not_joint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ)
    (hlaw : ∀ i, μ.map (ε i) = gaussianReal 0 1) (n : ℕ) (hn : 2 ≤ n) :
    (∀ i : Fin n, μ.map (fun ω => ε i ω) = μ.map (fun ω => ε 0 ω)) ∧
    μ.map (fun ω (i : Fin n) => ε i ω) ≠ μ.map (fun ω (_ : Fin n) => ε 0 ω) := by
  refine ⟨fun i => by rw [hlaw, hlaw], fun heq => ?_⟩
  have hX : Measurable fun ω (i : Fin n) => ε i ω := measurable_pi_iff.2 fun i => hm i
  have hY : Measurable fun ω (_ : Fin n) => ε 0 ω := measurable_pi_iff.2 fun _ => hm 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hD : MeasurableSet {x : Fin n → ℝ | x i0 = x i1} :=
    measurableSet_eq_fun (measurable_pi_apply i0) (measurable_pi_apply i1)
  -- under `X̃` the two coordinates coincide
  have hY1 : μ.map (fun ω (_ : Fin n) => ε 0 ω) {x : Fin n → ℝ | x i0 = x i1} = 1 := by
    rw [Measure.map_apply hY hD]
    have : (fun ω (_ : Fin n) => ε 0 ω) ⁻¹' {x : Fin n → ℝ | x i0 = x i1} = univ := by
      ext ω; simp
    rw [this, measure_univ]
  -- under `X` they coincide with probability `0`
  have hX0 : μ.map (fun ω (i : Fin n) => ε i ω) {x : Fin n → ℝ | x i0 = x i1} = 0 := by
    rw [Measure.map_apply hX hD]
    have hpre : (fun ω (i : Fin n) => ε i ω) ⁻¹' {x : Fin n → ℝ | x i0 = x i1} =
        (fun ω => (ε 0 ω, ε 1 ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω; simp [i0, i1]
    have hind : IndepFun (ε 0) (ε 1) μ := hi.indepFun (by decide)
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map (hm 0).aemeasurable
      (hm 1).aemeasurable).1 hind
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hpre, ← Measure.map_apply ((hm 0).prodMk (hm 1)) hdiag, hprod, hlaw, hlaw,
      Measure.prod_apply hdiag]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hsec : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
      ext y; simp [eq_comm]
    simp_rw [hsec, measure_singleton, lintegral_zero]
  rw [heq, hY1] at hX0
  exact one_ne_zero hX0

/-- The standing hypotheses of the previous statement are realized: the coordinates of the
product of standard Gaussian laws on `ℝ^ℕ`. -/
theorem source_partiel2526_remark_gaussian_model :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    (∀ i, Measurable (fun ω : ℕ → ℝ => ω i)) ∧ iIndepFun (fun i (ω : ℕ → ℝ) => ω i) P ∧
      ∀ i, P.map (fun ω : ℕ → ℝ => ω i) = gaussianReal 0 1 :=
  ⟨fun i => measurable_pi_apply i,
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id,
    fun i => Measure.infinitePi_map_eval _ i⟩

/-- Lines 327–328: to show that a sum is in `L²` it suffices that each summand is in `L²`. -/
theorem source_partiel2526_remark_sum_L2 {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
  memLp_finsetSum s hf

end
end ProSto.Gaussian
