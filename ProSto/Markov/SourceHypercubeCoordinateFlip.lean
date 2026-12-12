import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! A uniform coordinate flip on the discrete hypercube, `ch-markov.tex`
lines 522–526. The vertices use the product group (ℤ/2ℤ)ᵈ. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

private instance uniformOfFinset_univ_fin_probability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp
  exact ENNReal.div_self (by simp [NeZero.ne n]) (by simp)

/-- Add the ith coordinate unit vector in the mod-two product group. -/
def hypercubeFlip {d : ℕ} (x : Fin d → ZMod 2) (i j : Fin d) : ZMod 2 :=
  x j + if j = i then 1 else 0

/-- Only the selected bit changes, and its two possible values are exchanged. -/
theorem hypercubeFlip_bits {d : ℕ} (x : Fin d → ZMod 2) (i : Fin d) :
    (∀ j, j ≠ i → hypercubeFlip x i j = x j) ∧
    hypercubeFlip x i i = (if x i = 0 then 1 else 0) := by
  refine ⟨fun j hij => by simp [hypercubeFlip, hij], ?_⟩
  have hb (b : ZMod 2) : b + 1 = if b = 0 then 1 else 0 := by decide +revert
  simpa [hypercubeFlip] using hb (x i)

/-- Each transition is a uniform choice of a coordinate pushed forward by
the deterministic bit flip. -/
noncomputable def hypercubeFlipLaw (d : ℕ) [NeZero d] (x : Fin d → ZMod 2) :
    Measure (Fin d → ZMod 2) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))).map (hypercubeFlip x)

theorem hypercubeFlipLaw_entry (d : ℕ) [NeZero d] (x y : Fin d → ZMod 2) :
    hypercubeFlipLaw d x {y} = if ∃ i, hypercubeFlip x i = y then (d : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hj : Function.Injective (hypercubeFlip x) := by
    intro i j he
    by_contra hn
    have h := congrFun he i
    simp [hypercubeFlip, hn] at h
  rw [hypercubeFlipLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hy : ∃ i, hypercubeFlip x i = y
  · obtain ⟨i, rfl⟩ := hy
    have he : hypercubeFlip x ⁻¹' {hypercubeFlip x i} = {i} := by
      ext j
      exact hj.eq_iff
    rw [he, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    simp
  · have he : hypercubeFlip x ⁻¹' {y} = ∅ := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hy ⟨j, h⟩
    simp [he, hy]

/-- The construction for every initial law on the cube has the prescribed
uniform-coordinate rows. -/
theorem hypercubeFlip_chain (d : ℕ) [NeZero d]
    (ν : Measure (Fin d → ZMod 2)) [IsProbabilityMeasure ν] :
    ∃ S : SourceMarkovProcess (ℕ → Fin d → ZMod 2) (Fin d → ZMod 2),
      S.trajectory = id ∧ S.initialLaw = (fun x => ν {x}) ∧
      ∀ x y, S.transition x y = hypercubeFlipLaw d x {y} := by
  have hprob (x : Fin d → ZMod 2) : IsProbabilityMeasure (hypercubeFlipLaw d x) := by
    constructor
    simp [hypercubeFlipLaw, Measure.map_apply (measurable_of_countable _)]
  have hrows (x : Fin d → ZMod 2) := probabilityMeasure_atom_sum (hypercubeFlipLaw d x) (hprob x)
  exact ⟨sourceMarkovProcess_from_initial_kernel (fun x => ν {x})
    (probabilityMeasure_atom_sum ν inferInstance) (fun x y => hypercubeFlipLaw d x {y}) hrows,
    rfl, rfl, fun _ _ => rfl⟩

end ProSto.Markov
