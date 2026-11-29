import ProSto.Basics.StableLevyLocalM1PhysicalHorizon

/-! The actual exponentially weighted integral of capped physical-time
M1 distances on all finite horizons. All horizon measurability and
integrability are derived from actual cadlag paths and the J1 bridge. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalM1Integrand (x y : StableLevyLocalJ1Path) (H : ℝ≥0) : ℝ :=
  min 1 (stableLevyLocalM1PhysicalHorizonDistance x y H)

def stableLevyLocalM1Distance (x y : StableLevyLocalJ1Path) : ℝ :=
  ∫ H,stableLevyLocalM1Integrand x y H ∂stableLevyLocalJ1HorizonLaw

theorem stableLevyLocalM1Integrand_nonneg (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    0 ≤ stableLevyLocalM1Integrand x y H := le_min (by norm_num) (stableLevyLocalM1PhysicalHorizonDistance_nonneg x y H)

theorem stableLevyLocalM1Integrand_measurable (x y : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalM1Integrand x y) := measurable_const.min (stableLevyLocalM1PhysicalHorizonDistance_measurable x y)

theorem stableLevyLocalM1Integrand_integrable (x y : StableLevyLocalJ1Path) :
    Integrable (stableLevyLocalM1Integrand x y) stableLevyLocalJ1HorizonLaw :=
  Integrable.mono' (integrable_const (1 : ℝ)) (stableLevyLocalM1Integrand_measurable x y).aestronglyMeasurable
    (Eventually.of_forall (fun H => by
      rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyLocalM1Integrand_nonneg x y H)]
      exact min_le_left _ _))

theorem stableLevyLocalM1Distance_self (x : StableLevyLocalJ1Path) : stableLevyLocalM1Distance x x = 0 := by
  simp [stableLevyLocalM1Distance,stableLevyLocalM1Integrand,stableLevyLocalM1PhysicalHorizonDistance]

theorem stableLevyLocalM1Distance_comm (x y : StableLevyLocalJ1Path) : stableLevyLocalM1Distance x y = stableLevyLocalM1Distance y x := by
  unfold stableLevyLocalM1Distance stableLevyLocalM1Integrand stableLevyLocalM1PhysicalHorizonDistance
  simp only [dist_comm]

theorem stableLevyM1_min_one_triangle (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a+b) :
    min 1 c ≤ min 1 a+min 1 b := by
  by_cases hA : 1 ≤ a
  · rw [min_eq_left hA]
    have hn : 0 ≤ min 1 b := le_min (by norm_num) hb
    exact (min_le_left _ _).trans (by linarith)
  · by_cases hB : 1 ≤ b
    · rw [min_eq_left hB]
      have hn : 0 ≤ min 1 a := le_min (by norm_num) ha
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge hA),min_eq_right (le_of_not_ge hB)]
      exact (min_le_right _ _).trans hc

theorem stableLevyLocalM1Distance_triangle (x y z : StableLevyLocalJ1Path) :
    stableLevyLocalM1Distance x z ≤ stableLevyLocalM1Distance x y+stableLevyLocalM1Distance y z := by
  rw [stableLevyLocalM1Distance,stableLevyLocalM1Distance,stableLevyLocalM1Distance,
    ← integral_add (stableLevyLocalM1Integrand_integrable x y) (stableLevyLocalM1Integrand_integrable y z)]
  apply integral_mono (stableLevyLocalM1Integrand_integrable x z)
    ((stableLevyLocalM1Integrand_integrable x y).add (stableLevyLocalM1Integrand_integrable y z))
  intro H
  apply stableLevyM1_min_one_triangle _ _ _ (stableLevyLocalM1PhysicalHorizonDistance_nonneg x y H)
    (stableLevyLocalM1PhysicalHorizonDistance_nonneg y z H)
  exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) H.property).trans_eq (mul_add _ _ _)

theorem stableLevyLocalM1Distance_le_J1 (x y : StableLevyLocalJ1Path) :
    stableLevyLocalM1Distance x y ≤ stableLevyLocalJ1PhysicalDistance x y := by
  apply integral_mono (stableLevyLocalM1Integrand_integrable x y)
    (stableLevyLocalJ1PhysicalIntegrand_integrable x y)
  intro H
  exact min_le_min le_rfl (stableLevyLocalM1PhysicalHorizonDistance_le_J1 x y H)

end ProSto.Basics
