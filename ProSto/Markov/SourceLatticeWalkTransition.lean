import ProSto.Markov.SourceLatticeWalkUniformIncrements
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Basic

/-! The lattice walk's transition matrix in `ch-markov.tex` lines 445–451. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- A lattice vector is a signed coordinate direction exactly when its
integer ℓ¹ length is one. -/
theorem mem_latticeStepDirections_iff {d : ℕ} (v : Fin d → ℤ) :
    v ∈ latticeStepDirections d ↔ ∑ i, (v i).natAbs = 1 := by
  constructor
  · intro h
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp h
    cases b <;> simp [signedCoordinateStep, apply_ite]
  · intro h
    have exists_i : ∃ i, (v i).natAbs ≠ 0 := by
      by_contra! ha
      simp [ha] at h
    obtain ⟨i, hi⟩ := exists_i
    have hsplit := Finset.sum_erase_add Finset.univ (fun j => (v j).natAbs) (Finset.mem_univ i)
    rw [h] at hsplit
    have hi1 : (v i).natAbs = 1 := by omega
    have hz (j : Fin d) (hj : j ≠ i) : v j = 0 := by
      have hzero : ∑ k ∈ Finset.univ.erase i, (v k).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hzero) j (by simp [hj]))
    rcases Int.natAbs_eq (v i) with hpos | hneg
    · refine Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa [signedCoordinateStep, hi1] using hpos.symm
      · simp [signedCoordinateStep, hj, hz j hj]
    · refine Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa [signedCoordinateStep, hi1] using hneg.symm
      · simp [signedCoordinateStep, hj, hz j hj]

/-- From x, the transition law is the translate of the uniform step law. -/
noncomputable def latticeWalkStepKernel (d : ℕ) (hd : 0 < d) :
    Kernel (Fin d → ℤ) (Fin d → ℤ) :=
  Kernel.ofFunOfCountable fun x => (latticeStepUniformLaw d hd).toMeasure.map (fun v => x + v)

theorem latticeWalkStepKernel_markov (d : ℕ) (hd : 0 < d) :
    IsMarkovKernel (latticeWalkStepKernel d hd) := by
  constructor
  intro x
  change IsProbabilityMeasure ((latticeStepUniformLaw d hd).toMeasure.map (fun v => x + v))
  constructor
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Translating the step law identifies an endpoint atom with the atom of
the actual displacement. -/
theorem latticeWalkStepKernel_displacement (d : ℕ) (hd : 0 < d) (x y : Fin d → ℤ) :
    latticeWalkStepKernel d hd x {y} = (latticeStepUniformLaw d hd).toMeasure {y - x} := by
  change (latticeStepUniformLaw d hd).toMeasure.map (fun v => x + v) {y} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (fun v => x + v) ⁻¹' {y} = {y - x} := by
    ext v
    change x + v = y ↔ v = y - x
    exact ⟨eq_sub_of_add_eq', add_eq_of_eq_sub'⟩
  rw [he]

/-- The atom at y has mass 1/(2d) exactly when |x−y|₁=1. -/
theorem latticeWalkStepKernel_atom (d : ℕ) (hd : 0 < d) (x y : Fin d → ℤ) :
    latticeWalkStepKernel d hd x {y} =
      if ∑ i, (x i - y i).natAbs = 1 then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
  have habs (i : Fin d) : (y i - x i).natAbs = (x i - y i).natAbs := by
    rw [← neg_sub (x i) (y i), Int.natAbs_neg]
  simp only [latticeWalkStepKernel_displacement, latticeStepUniformLaw_atom,
    mem_latticeStepDirections_iff, Pi.sub_apply, habs]

/-- Conditioning the position plus its independent next step on the occupied
state gives the same transition probability on the original sample space. -/
theorem latticeWalkStepKernel_conditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (hd : 0 < d) (X D : Ω → Fin d → ℤ)
    (hm : Measurable X) (hD : HasLaw D (latticeStepUniformLaw d hd).toMeasure P)
    (hi : IndepFun X D P) (x y : Fin d → ℤ) (hx : 0 < P (X ⁻¹' {x})) :
    P[{ω | X ω + D ω = y} | X ⁻¹' {x}] = latticeWalkStepKernel d hd x {y} := by
  have he : (X ⁻¹' {x}) ∩ {ω | X ω + D ω = y} = (X ⁻¹' {x}) ∩ (D ⁻¹' {y - x}) := by
    ext ω
    change (X ω = x ∧ X ω + D ω = y) ↔ (X ω = x ∧ D ω = y - x)
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, eq_sub_of_add_eq' h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, add_eq_of_eq_sub' h⟩
  rw [cond_apply (hm (measurableSet_singleton _)), he,
    hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    ← mul_assoc, ENNReal.inv_mul_cancel hx.ne' (measure_ne_top _ _), one_mul,
    ← Measure.map_apply_of_aemeasurable hD.aemeasurable (measurableSet_singleton _), hD.map_eq,
    latticeWalkStepKernel_displacement]

end ProSto.Markov
