import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import ProSto.Basics.UniformPMF

/-! The iid uniform signed coordinate steps and independent initial position
of the simple lattice walk, `ch-markov.tex` lines 439–443. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- The integer vector ±eᵢ, represented by its coordinates. -/
def signedCoordinateStep {d : ℕ} (s : Fin d × Bool) (j : Fin d) : ℤ :=
  if j = s.1 then (if s.2 then 1 else -1) else 0

private theorem signedCoordinateStep_injective (d : ℕ) :
    Function.Injective (@signedCoordinateStep d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := congrFun h i
  by_cases he : i = j
  · subst j
    cases a <;> cases b <;> simp_all [signedCoordinateStep]
  · cases a <;> simp [signedCoordinateStep, he] at hi

/-- The finite set of all possible increments. -/
def latticeStepDirections (d : ℕ) : Finset (Fin d → ℤ) := Finset.univ.image signedCoordinateStep

theorem latticeStepDirections_card (d : ℕ) : (latticeStepDirections d).card = 2 * d := by
  simp [latticeStepDirections, Finset.card_image_of_injective _ (signedCoordinateStep_injective d), Nat.mul_comm]

/-- The uniform law on the signed basis vectors, available for d ≥ 1. -/
noncomputable def latticeStepUniformLaw (d : ℕ) (hd : 0 < d) : PMF (Fin d → ℤ) :=
  uniformPMF (latticeStepDirections d) (Finset.card_pos.mp (by rw [latticeStepDirections_card]; omega))

theorem latticeStepUniformLaw_atom (d : ℕ) (hd : 0 < d) (v : Fin d → ℤ) :
    (latticeStepUniformLaw d hd).toMeasure {v} =
      if v ∈ latticeStepDirections d then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), latticeStepUniformLaw,
    uniformPMF_apply, latticeStepDirections_card]
  push_cast
  rfl

/-- For any starting distribution, the product with the infinite iid
innovation law realizes the specified uniform increments and independence
from the entire innovation sequence. Coordinate n is increment εₙ₊₁. -/
theorem latticeWalk_initial_iid_steps (d : ℕ) (hd : 0 < d)
    (ν : Measure (Fin d → ℤ)) [IsProbabilityMeasure ν] :
    let U := (latticeStepUniformLaw d hd).toMeasure
    let W := Measure.infinitePi (fun _ : ℕ => U)
    let P := ν.prod W
    HasLaw Prod.fst ν P ∧ HasLaw Prod.snd W P ∧ IndepFun Prod.fst Prod.snd P ∧
      iIndepFun (fun (n : ℕ) ω => ω.2 n) P ∧ ∀ n : ℕ, HasLaw (fun ω => ω.2 n) U P := by
  let U := (latticeStepUniformLaw d hd).toMeasure
  let W := Measure.infinitePi (fun _ : ℕ => U)
  let P := ν.prod W
  have hs : HasLaw Prod.snd W P := measurePreserving_snd.hasLaw
  have hc (n : ℕ) : HasLaw (fun ω => ω.2 n) U P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).hasLaw.comp hs
  refine ⟨measurePreserving_fst.hasLaw, hs, indepFun_prod measurable_id measurable_id, ?_, hc⟩
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hc measurable_snd.aemeasurable).mpr hs

end ProSto.Markov
