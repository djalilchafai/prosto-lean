import ProSto.Basics.StableLevyLocalJ1PhysicalHorizonDistance

/-! The integral of actual physical-horizon J1 distances and the derived
normalized-horizon metric have exactly the same convergent sequences.
Near-zero and unbounded horizons require no artificial uniform factor. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1PhysicalIntegrand (x y : StableLevyLocalJ1Path) (H : ℝ≥0) : ℝ :=
  min 1 (stableLevyLocalJ1PhysicalHorizonDistance x y H)

def stableLevyLocalJ1PhysicalDistance (x y : StableLevyLocalJ1Path) : ℝ :=
  ∫ H,stableLevyLocalJ1PhysicalIntegrand x y H ∂stableLevyLocalJ1HorizonLaw

theorem stableLevyLocalJ1PhysicalIntegrand_measurable (x y : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalJ1PhysicalIntegrand x y) :=
  measurable_const.min (stableLevyLocalJ1PhysicalHorizonDistance_measurable x y)

theorem stableLevyLocalJ1PhysicalIntegrand_nonneg (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    0 ≤ stableLevyLocalJ1PhysicalIntegrand x y H :=
  le_min (by norm_num) (stableLevyLocalJ1PhysicalHorizonDistance_nonneg x y H)

theorem stableLevyLocalJ1PhysicalIntegrand_integrable (x y : StableLevyLocalJ1Path) :
    Integrable (stableLevyLocalJ1PhysicalIntegrand x y) stableLevyLocalJ1HorizonLaw :=
  Integrable.mono' (integrable_const (1 : ℝ)) (stableLevyLocalJ1PhysicalIntegrand_measurable x y).aestronglyMeasurable
    (Eventually.of_forall (fun H => by
      rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyLocalJ1PhysicalIntegrand_nonneg x y H)]
      exact min_le_left _ _))

theorem stableLevyLocalJ1PhysicalDistance_tendsto_iff (x : ℕ → StableLevyLocalJ1Path) (y : StableLevyLocalJ1Path) :
    Tendsto (fun n => stableLevyLocalJ1PhysicalDistance (x n) y) atTop (𝓝 0) ↔
      Tendsto (fun n => dist (x n) y) atTop (𝓝 0) := by
  constructor
  · intro h
    apply stableLevy_bounded_integral_comparison stableLevyLocalJ1HorizonLaw
      (fun n => stableLevyLocalJ1PhysicalIntegrand (x n) y)
      (fun n => stableLevyLocalJ1DistanceIntegrand (x n) y)
      (fun H : ℝ≥0 => max 1 (max 1 (H : ℝ)/(H : ℝ)))
      (fun n => stableLevyLocalJ1PhysicalIntegrand_measurable _ _)
      (fun n => stableLevyLocalJ1DistanceIntegrand_measurable _ _)
      (fun n H => stableLevyLocalJ1PhysicalIntegrand_nonneg _ _ _)
      (fun n H => min_le_left _ _)
      (fun n H => stableLevyLocalJ1DistanceIntegrand_nonneg _ _ _)
      (fun n H => min_le_left _ _) _ h
    have hz : ∀ᵐ H : ℝ≥0 ∂stableLevyLocalJ1HorizonLaw,H ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with H hH
    intro n
    exact stableLevy_min_one_comparison _ _ _ (stableLevyLocalJ1PhysicalHorizonDistance_nonneg _ _ _) dist_nonneg
      (stableLevyLocalJ1PhysicalHorizonDistance_lower (x n) y H (pos_iff_ne_zero.mpr hH))
  · intro h
    apply stableLevy_bounded_integral_comparison stableLevyLocalJ1HorizonLaw
      (fun n => stableLevyLocalJ1DistanceIntegrand (x n) y)
      (fun n => stableLevyLocalJ1PhysicalIntegrand (x n) y)
      (fun H : ℝ≥0 => max 1 ((H : ℝ)*max 1 |(H : ℝ)⁻¹|))
      (fun n => stableLevyLocalJ1DistanceIntegrand_measurable _ _)
      (fun n => stableLevyLocalJ1PhysicalIntegrand_measurable _ _)
      (fun n H => stableLevyLocalJ1DistanceIntegrand_nonneg _ _ _)
      (fun n H => min_le_left _ _)
      (fun n H => stableLevyLocalJ1PhysicalIntegrand_nonneg _ _ _)
      (fun n H => min_le_left _ _) _ h
    exact Eventually.of_forall (fun H n => stableLevy_min_one_comparison _ _ _ dist_nonneg
      (stableLevyLocalJ1PhysicalHorizonDistance_nonneg _ _ _)
      (stableLevyLocalJ1PhysicalHorizonDistance_upper (x n) y H))

end ProSto.Basics
