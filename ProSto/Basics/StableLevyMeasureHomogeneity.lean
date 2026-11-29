import ProSto.Basics.StableLevyDensityScaling

/-! Actual homogeneity of the asymmetric power-law Lévy measure, derived
by change of variables in its density. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyPositiveDensity_scale_inverse (α p c y : ℝ) (hc : 0 < c) :
    ENNReal.ofReal c⁻¹*stableLevyPositiveDensity α p (y/c) =
      ENNReal.ofReal (c^α)*stableLevyPositiveDensity α p y := by
  by_cases hy : 0 < y
  · simp only [stableLevyPositiveDensity,ite_eq_left (div_pos hy hc),ite_eq_left hy]
    rw [
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      ← ENNReal.ofReal_mul (rpow_pos_of_pos hc α).le]
    congr 1
    have hp : c⁻¹/(c^(-(α+1))) = c^α := by
      rw [Real.rpow_neg hc.le,div_inv_eq_mul,← Real.rpow_neg_one,
        ← Real.rpow_add hc]
      congr 1
      ring
    rw [Real.div_rpow hy.le hc.le]
    calc
      _ = (c⁻¹/c^(-(α+1)))*(α*p*y^(-(α+1))) := by ring
      _ = _ := by rw [hp]
  · have hyc : ¬0 < y/c := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hy) hc.le)
    simp only [stableLevyPositiveDensity,ite_eq_right hy,ite_eq_right hyc,mul_zero]

theorem stableLevyPositiveMeasure_homogeneity (α p c : ℝ) (hc : 0 < c) :
    (stableLevyPositiveMeasure α p).map (fun x => c*x) =
      ENNReal.ofReal (c^α) • stableLevyPositiveMeasure α p := by
  rw [stableLevyPositiveMeasure,stableLevy_map_withDensity_mul _
    (stableLevyPositiveDensity_measurable α p) c hc]
  have he : (fun y => ENNReal.ofReal c⁻¹*stableLevyPositiveDensity α p (y/c)) =
      fun y => ENNReal.ofReal (c^α)*stableLevyPositiveDensity α p y :=
    funext (stableLevyPositiveDensity_scale_inverse α p c · hc)
  rw [he]
  ext s hs
  rw [withDensity_apply _ hs,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ hs,
    lintegral_const_mul _ (stableLevyPositiveDensity_measurable α p)]

theorem stableLevyJumpMeasure_homogeneity (α p c : ℝ) (hc : 0 < c) :
    (stableLevyJumpMeasure α p).map (fun x => c*x) =
      ENNReal.ofReal (c^α) • stableLevyJumpMeasure α p := by
  have hm : Measurable (fun x : ℝ => c*x) := by fun_prop
  have he : ((stableLevyPositiveMeasure α (1-p)).map (fun x : ℝ => -x)).map (fun x => c*x) =
      ((stableLevyPositiveMeasure α (1-p)).map (fun x => c*x)).map (fun x : ℝ => -x) := by
    rw [Measure.map_map hm measurable_neg,Measure.map_map measurable_neg hm]
    congr 1
    funext x
    simp
  rw [stableLevyJumpMeasure,Measure.map_add _ _ hm,stableLevyPositiveMeasure_homogeneity α p c hc,
    he,stableLevyPositiveMeasure_homogeneity α (1-p) c hc,Measure.map_smul]
  rw [smul_add]
  exact measurable_neg.aemeasurable

end ProSto.Basics
