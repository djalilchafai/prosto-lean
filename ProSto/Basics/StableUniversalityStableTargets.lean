import ProSto.Basics.StableUniversalityPowerModulusNoAtoms
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Explicit target scope for the stable-universality boundary. The entire
standard real alpha-stable characteristic family, with arbitrary location,
positive scale and every skewness (including alpha1 and Gaussian alpha2), is
displayed. Its atomlessness is DERIVED from its modulus, not postulated.
No domain-of-attraction or original-walk convergence contract is introduced. -/
open MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

/-- Standard real stable characteristic phase (scale coefficient c=σ^α).
The conventional alpha1 logarithmic phase and totalized t0 are explicit. -/
def stableUniversalityStablePhase (α β c m t : ℝ) : ℝ :=
  if α=1 then m*t-c*β*(2/Real.pi)*t*Real.log |t|
  else m*t+c*β*|t|^α*(t/|t|)*Real.tan (Real.pi*α/2)

lemma stableUniversality_standard_stable_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (α β c m : ℝ) (hα : 0<α) (hc : 0<c)
    (hφ : ∀ t : ℝ, charFun ν t=Complex.exp
      (((-c*|t|^α : ℝ) : ℂ)+(stableUniversalityStablePhase α β c m t : ℂ)*Complex.I)) :
    NullSingletonClass ν := by
  apply stableUniversality_power_modulus_noAtoms ν hα hc
  intro t
  rw [hφ,Complex.norm_exp]
  congr 1
  simp

lemma stableUniversality_gaussian_positive_variance_noAtoms (m : ℝ) (v : ℝ≥0) (hv : 0<v) :
    NullSingletonClass (gaussianReal m v) := by
  apply stableUniversality_power_modulus_noAtoms (gaussianReal m v)
    (α := 2) (c := (v : ℝ)/2) (by norm_num) (by exact_mod_cast (half_pos hv))
  intro t
  rw [charFun_gaussianReal,Complex.norm_exp]
  congr 1
  simp [Real.rpow_two,Complex.mul_re,pow_two]
  ring

end ProSto.Basics
