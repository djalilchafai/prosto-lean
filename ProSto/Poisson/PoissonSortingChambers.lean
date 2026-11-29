import ProSto.Poisson.PoissonUniformSortingMap
import Mathlib.GroupTheory.Perm.Fin

/-! Finite chamber decomposition underlying the source STU density. -/
open MeasureTheory Set Function
noncomputable section
namespace ProSto.Poisson

theorem poisson_strict_order_measurable (n : ℕ) :
    MeasurableSet {w : Fin n → ℝ | StrictMono w} := by
  change MeasurableSet {w : Fin n → ℝ | ∀ i j, i < j → w i < w j}
  simp only [← Set.iInter_ofPred]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- Distinct coordinates have exactly one strict ordering permutation. -/
theorem poisson_strict_order_unique (n : ℕ) (w : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) (hs : StrictMono (w ∘ σ)) (ht : StrictMono (w ∘ τ)) :
    σ = τ := by
  have he := Tuple.unique_monotone hs.monotone ht.monotone
  have hi : Function.Injective w := by
    intro i j hij
    have h := hs.injective (show (w ∘ σ) (σ.symm i) = (w ∘ σ) (σ.symm j) by simpa using hij)
    exact σ.symm.injective h
  apply Equiv.ext
  intro i
  exact hi (congrFun he i)

/-- An invariant measure with no coordinate ties sorts to factorial times
its restriction to the strict order chamber. This is the cube decomposition
in the printed proof, before specializing to uniform coordinates. -/
theorem poisson_sort_map_chamber (n : ℕ) (μ : Measure (Fin n → ℝ))
    (hinv : ∀ σ : Equiv.Perm (Fin n), μ.map (fun w => w ∘ σ) = μ)
    (hties : ∀ᵐ w ∂μ, Function.Injective w) :
    μ.map (poissonUniformSort n) = (n.factorial : ℕ) • μ.restrict {w | StrictMono w} := by
  classical
  ext A hA
  let B := {w : Fin n → ℝ | StrictMono w} ∩ A
  have hB : MeasurableSet B := (poisson_strict_order_measurable n).inter hA
  have hperm (σ : Equiv.Perm (Fin n)) : Measurable (fun w : Fin n → ℝ => w ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hdis : Pairwise (Disjoint on (fun σ : Equiv.Perm (Fin n) =>
      (fun w : Fin n → ℝ => w ∘ σ) ⁻¹' B)) := by
    intro σ τ hne
    apply Set.disjoint_left.mpr
    intro w hwσ hwτ
    exact hne (poisson_strict_order_unique n w σ τ hwσ.1 hwτ.1)
  have he : (poissonUniformSort n ⁻¹' A) =ᵐ[μ]
      ⋃ σ : Equiv.Perm (Fin n), (fun w : Fin n → ℝ => w ∘ σ) ⁻¹' B := by
    filter_upwards [hties] with w hw
    apply propext
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨Tuple.sort w, poissonUniformSort_strictMono n w hw, h⟩
    · intro h
      obtain ⟨σ, hs, ha⟩ := Set.mem_iUnion.mp h
      have hs' := Tuple.comp_sort_eq_comp_iff_monotone.mpr hs.monotone
      change (w ∘ Tuple.sort w) ∈ A
      rw [← hs']
      exact ha
  rw [Measure.map_apply (poissonUniformSort_measurable n) hA, measure_congr he,
    measure_iUnion hdis (fun σ => hB.preimage (hperm σ))]
  have hm (σ : Equiv.Perm (Fin n)) : μ ((fun w : Fin n → ℝ => w ∘ σ) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply (hperm σ) hB, hinv σ]
  simp_rw [hm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp only [Measure.smul_apply, Measure.restrict_apply hA, B, Set.inter_comm A]

end ProSto.Poisson
