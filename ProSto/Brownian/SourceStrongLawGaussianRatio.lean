import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.MBSLLNAllPositiveMomentsLp

/-! The Gaussian scaling calculation and its probability consequence in the
French Brownian strong-law proof, lines 856–859. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The actual variables B_t and √t B₁ have the same law. For every positive
real p, the finite p-moment of the actual ratio is both of the printed quotients. -/
theorem IsFrenchSourceBrownian.strongLaw_gaussian_ratio_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (p : ℝ) (hp : 0 < p) :
    let X := fun t ω => B t ω 0
    HasLaw (X 1) (gaussianReal 0 1) P ∧
    (∀ t : ℝ≥0, IdentDistrib (X t) (fun ω => Real.sqrt (t : ℝ) * X 1 ω) P P) ∧
    Integrable (fun ω => |X 1 ω| ^ p) P ∧
    (∫ ω, |X 1 ω| ^ p ∂P) = standardGaussianAbsMoment p ∧
    (∀ t : ℝ≥0, 0 < t →
      Integrable (fun ω => |X t ω / (t : ℝ)| ^ p) P ∧
      (∫ ω, |X t ω / (t : ℝ)| ^ p ∂P) = (∫ ω, |X 1 ω| ^ p ∂P) / (t : ℝ) ^ (p/2) ∧
      (∫ ω, |X t ω / (t : ℝ)| ^ p ∂P) = standardGaussianAbsMoment p / (t : ℝ) ^ (p/2)) := by
  let X := fun t ω => B t ω 0
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have h1 : HasLaw (X 1) (gaussianReal 0 1) P := hX.toIsPreBrownianReal.hasLaw_eval 1
  have hi := standardGaussianAbsMoment_integrable p hp
  have hmoment : (∫ ω, |X 1 ω| ^ p ∂P) = standardGaussianAbsMoment p :=
    h1.integral_comp hi.aestronglyMeasurable
  refine ⟨h1, ?_, h1.integrable_comp hi, hmoment, ?_⟩
  · intro t
    have ht := hX.toIsPreBrownianReal.hasLaw_eval t
    have hs : HasLaw (fun ω => Real.sqrt (t : ℝ) * X 1 ω) (gaussianReal 0 t) P := by
      simpa using sqrt_mul_standard_gaussian_hasLaw P (X 1) h1 (t : ℝ) t.coe_nonneg
    exact ⟨ht.aemeasurable, hs.aemeasurable, ht.map_eq.trans hs.map_eq.symm⟩
  · intro t ht
    have hmem := brownian_ratio_memLp hX t ht.ne' p hp
    have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp)
    have heq := brownian_ratio_rpow_moment hX t ht.ne' p hp
    exact ⟨by simpa [X, Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le, abs_div] using hint,
      by rw [hmoment]; exact heq, heq⟩

/-- All positive real orders, including p below one, give decay of the actual
Lp size and convergence in probability. -/
theorem IsFrenchSourceBrownian.strongLaw_gaussian_ratio_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (p : ℝ) (hp : 0 < p) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
    (∀ t : ℝ≥0, 0 < t → MemLp (Y t) (ENNReal.ofReal p) P) ∧
    Tendsto (fun t => ∫ ω, |Y t ω| ^ p ∂P) atTop (𝓝 0) ∧
    Tendsto (fun t => lpNorm (Y t) (ENNReal.ofReal p) P) atTop (𝓝 0) ∧
    TendstoInMeasure P Y atTop (fun _ => 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun t => P.real {ω | ε ≤ |Y t ω|}) atTop (𝓝 0)) := by
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hmeasure := brownian_ratio_tendstoInMeasure hX p hp
  refine ⟨fun t ht => brownian_ratio_memLp hX t ht.ne' p hp,
    brownian_ratio_rpow_moment_tendsto_zero hX p hp,
    brownian_ratio_lpNorm_tendsto_zero hX p hp, hmeasure, ?_⟩
  simpa only [sub_zero, Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp hmeasure

end ProSto.Brownian
