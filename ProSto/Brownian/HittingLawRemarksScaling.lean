import ProSto.Brownian.LevyCorrectedCDF

/-! First-hit remarks, French728–764 / English712–749: actual law scaling
and median transport, including the zero-level atom. This stage does not
claim mode, tails, moments, or the full remarks. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem levyGaussianInverseLaw_scaling (a : ℝ) :
    levyGaussianInverseLaw a = (levyGaussianInverseLaw 1).map (fun t => a^2*t) := by
  rw [levyGaussianInverseLaw,levyGaussianInverseLaw,
    Measure.map_map (by fun_prop) (by unfold levyInverseSquare;fun_prop)]
  congr 1
  funext x
  simp [levyInverseSquare,div_eq_mul_inv]

theorem brownian_actual_hitting_inverse_chi_square {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) : P.map (brownianLevelHittingReal B a) = levyGaussianInverseLaw a := by
  rw [bmdens_inverse_square_law P F hc B hB hm a,levyGaussianInverseLaw]
  rw [← (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq,
    Measure.map_map (by unfold levyInverseSquare;fun_prop) (hm 1)]
  rfl

theorem brownian_actual_hitting_scaling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) : P.map (brownianLevelHittingReal B a) =
      P.map (fun ω => a^2 * brownianLevelHittingReal B 1 ω) := by
  rw [brownian_actual_hitting_inverse_chi_square P F hc B hB hm a,
    levyGaussianInverseLaw_scaling]
  let : P.IsComplete := hc.ambient_isComplete
  have hmeas := brownian_level_hit_real_measurable P B hm hB.cont 1
  rw [← brownian_actual_hitting_inverse_chi_square P F hc B hB hm 1,
    Measure.map_map (by fun_prop) hmeas]
  rfl

/-- Median in the usual two closed-half-line sense; no uniqueness or density
is assumed by this definition. -/
def hittingLawIsMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
    (1/2 : ℝ≥0∞) ≤ μ (Iic m) ∧ (1/2 : ℝ≥0∞) ≤ μ (Ici m)

theorem hittingLawIsMedian_scale_iff (μ : Measure ℝ) (m c : ℝ) (hc : 0<c) :
    hittingLawIsMedian (μ.map (fun t => c*t)) (c*m) ↔ hittingLawIsMedian μ m := by
  have hl : (fun t : ℝ => c*t) ⁻¹' Iic (c*m) = Iic m := by
    ext t
    simp only [mem_preimage,mem_Iic,mul_le_mul_iff_right₀ hc]
  have hr : (fun t : ℝ => c*t) ⁻¹' Ici (c*m) = Ici m := by
    ext t
    simp only [mem_preimage,mem_Ici,mul_le_mul_iff_right₀ hc]
  have hmeas : Measurable (fun t : ℝ => c*t) := by fun_prop
  unfold hittingLawIsMedian
  rw [Measure.map_apply hmeas measurableSet_Iic,
    Measure.map_apply hmeas measurableSet_Ici,hl,hr]

theorem levyGaussianInverseLaw_median_scaling (a m : ℝ) (ha : a≠0) :
    hittingLawIsMedian (levyGaussianInverseLaw a) (a^2*m) ↔
      hittingLawIsMedian (levyGaussianInverseLaw 1) m := by
  rw [levyGaussianInverseLaw_scaling]
  exact hittingLawIsMedian_scale_iff _ m _ (sq_pos_of_ne_zero ha)

end ProSto.Brownian
