import ProSto.Brownian.SourceKolmogorovFloorCeiling
import ProSto.Brownian.KolmogorovTimeScaling

/-! Arbitrary-horizon time rescaling and stationary dyadic neighbors. -/
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Brownian

theorem english_kolmogorov_rescale_horizon {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε : ℝ) (hε : 0 < ε) (c : ℝ≥0∞)
    (h : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) ≤ c * edist s t ^ (1 + ε))
    (T s t : ℝ≥0) :
    (∫⁻ ω, edist (X (T*s) ω) (X (T*t) ω) ^ p ∂P) ≤
      (c * (T : ℝ≥0∞) ^ (1 + ε)) * edist s t ^ (1 + ε) := by
  simpa only [kolcon_scale_edist, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1 + ε),
    ← mul_assoc] using h (T*s) (T*t)

theorem english_kolmogorov_stationary_endpoints :
    let s : unitInterval := 0
    let t : unitInterval := 1
    s < t ∧ 1 / (2 : ℝ) ≤ (t : ℝ) - s ∧ (t : ℝ) - s ≤ 1 ∧
      kolmogorovFloorPoint 0 s = kolmogorovFloorPoint 1 s ∧
      kolmogorovCeilPoint 0 t = kolmogorovCeilPoint 1 t := by
  norm_num [kolmogorovFloorPoint, kolmogorovCeilPoint, kolmogorovGridPoint,
    kolconFloorIndex, kolmogorovCeilIndex]

end ProSto.Brownian
