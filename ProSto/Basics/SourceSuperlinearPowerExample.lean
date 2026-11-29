import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The class Phi and its real-power example, ch-rappels.tex:697–699.
The source R_+ is the full nonnegative real line, represented by NNReal.
No integrability, random-variable or moment premise enters this example. -/
open Filter
open scoped NNReal
namespace ProSto.Basics

/-- The literal source class Phi: increasing nonnegative functions whose
ratio to the identity tends to positive infinity. -/
def sourceSuperlinearPotentials : Set (ℝ≥0 → ℝ≥0) :=
  {φ | Monotone φ ∧ Tendsto (fun x => φ x / x) atTop atTop}

/-- Every real exponent p>1 gives the source example x ↦ x^p in Phi.
The domain includes zero; no integrality restriction is imposed on p. -/
theorem source_rpow_mem_superlinearPotentials (p : ℝ) (hp : 1 < p) :
    (fun x : ℝ≥0 => x ^ p) ∈ sourceSuperlinearPotentials := by
  refine ⟨fun _ _ hxy => NNReal.rpow_le_rpow hxy (by linarith), ?_⟩
  have hlimit := NNReal.tendsto_rpow_atTop (sub_pos.mpr hp)
  simpa only [NNReal.rpow_sub_one' (ne_of_gt (sub_pos.mpr hp))] using hlimit

end ProSto.Basics
