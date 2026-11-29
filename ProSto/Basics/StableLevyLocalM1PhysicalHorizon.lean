import ProSto.Basics.StableLevyM1PositiveScalingDistance
import ProSto.Basics.StableLevyLocalJ1PhysicalMetricSpace

/-! Actual physical-time finite-horizon M1 distances. The exact infimum
uses genuine ordered completed-graph parametrizations, with time errors
scaled by the actual horizon and unscaled value errors. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalM1PhysicalRestriction (x : StableLevyLocalJ1Path) (H : ℝ≥0) : StableLevyM1Path :=
  stableLevyM1PathOfJ1 (stableLevyLocalJ1PhysicalRestriction x H)

def stableLevyLocalM1PhysicalHorizonDistance (x y : StableLevyLocalJ1Path) (H : ℝ≥0) : ℝ :=
  (H : ℝ)*dist (stableLevyLocalM1PhysicalRestriction x H) (stableLevyLocalM1PhysicalRestriction y H)

theorem stableLevyLocalM1PhysicalRestriction_measurable (x : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalM1PhysicalRestriction x) :=
  stableLevyM1PathOfJ1_continuous.measurable.comp (stableLevyLocalJ1PhysicalRestriction_measurable x)

theorem stableLevyLocalM1PhysicalHorizonDistance_measurable (x y : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalM1PhysicalHorizonDistance x y) :=
  (show Measurable (fun H : ℝ≥0 => (H : ℝ)) by fun_prop).mul
    ((stableLevyLocalM1PhysicalRestriction_measurable x).dist (stableLevyLocalM1PhysicalRestriction_measurable y))

theorem stableLevyLocalM1PhysicalHorizonDistance_nonneg (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    0 ≤ stableLevyLocalM1PhysicalHorizonDistance x y H := mul_nonneg H.property dist_nonneg

theorem stableLevyLocalM1PhysicalHorizonDistance_le_J1 (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    stableLevyLocalM1PhysicalHorizonDistance x y H ≤ stableLevyLocalJ1PhysicalHorizonDistance x y H :=
  mul_le_mul_of_nonneg_left (stableLevyM1_dist_le_J1dist _ _) H.property

theorem stableLevyLocalM1PhysicalHorizonDistance_clock_formula
    (x y : StableLevyLocalJ1Path) (H : ℝ≥0) (hH : 0 < H) :
    ENNReal.ofReal (stableLevyLocalM1PhysicalHorizonDistance x y H) =
      ⨅ p : StableLevyM1Parametrization (stableLevyLocalJ1Restriction x H),
      ⨅ q : StableLevyM1Parametrization (stableLevyLocalJ1Restriction y H),
      ⨆ s : StableLevyJ1Time,
        max (ENNReal.ofReal (H : ℝ)*edist (p.curve s).val.1 (q.curve s).val.1)
          (edist (p.curve s).val.2 (q.curve s).val.2) := by
  have hHR : (0 : ℝ) ≤ (H : ℝ) := H.property
  have hpos : (0 : ℝ) < H := hH
  haveI : Nonempty (StableLevyM1Parametrization (stableLevyLocalJ1Restriction x H)) := stableLevyM1Parametrization_nonempty _
  haveI : Nonempty (StableLevyM1Parametrization (stableLevyLocalJ1Restriction y H)) := stableLevyM1Parametrization_nonempty _
  have hpoint (a b : ℝ) : ENNReal.ofReal (H : ℝ)*edist ((H : ℝ)⁻¹*a) ((H : ℝ)⁻¹*b) = edist a b := by
    simp only [edist_dist,Real.dist_eq]
    rw [← ENNReal.ofReal_mul hHR]
    congr 1
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hpos),← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
  unfold stableLevyLocalM1PhysicalHorizonDistance
  rw [ENNReal.ofReal_mul hHR,← edist_dist]
  change ENNReal.ofReal (H : ℝ)*stableLevyM1EDist
    (stableLevyM1ValueScale ((H : ℝ)⁻¹) (stableLevyLocalJ1Restriction x H))
    (stableLevyM1ValueScale ((H : ℝ)⁻¹) (stableLevyLocalJ1Restriction y H)) = _
  rw [stableLevyM1EDist_valueScale_formula _ _ _ (inv_pos.mpr hpos),ENNReal.mul_iInf (by simp)]
  congr 1
  funext p
  rw [ENNReal.mul_iInf (by simp)]
  congr 1
  funext q
  unfold stableLevyM1ParametricCost
  rw [ENNReal.mul_iSup]
  congr 1
  funext s
  change ENNReal.ofReal (H : ℝ)*edist ((p.curve s).val.1,(H : ℝ)⁻¹*(p.curve s).val.2)
    ((q.curve s).val.1,(H : ℝ)⁻¹*(q.curve s).val.2) = _
  rw [Prod.edist_eq,mul_max,hpoint]

end ProSto.Basics
