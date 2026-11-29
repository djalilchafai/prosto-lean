import ProSto.Basics.StableLevyLocalJ1HorizonLaw
import ProSto.Basics.StableLevyJ1SeparableMeasurable

/-! Actual half-line cadlag paths and the exponentially weighted
integral of bounded finite-horizon J1 distances. Horizon restriction
measurability and integrability are derived from actual cadlag paths;
no half-line topology or weak limit is supplied as a premise. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

structure StableLevyLocalJ1Path where
  val : ℝ≥0 → ℝ
  cadlag : IsCadlag val

@[ext] theorem StableLevyLocalJ1Path.ext {x y : StableLevyLocalJ1Path} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : Inhabited StableLevyLocalJ1Path := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

def stableLevyLocalJ1Restriction (x : StableLevyLocalJ1Path) (T : ℝ≥0) : StableLevyJ1Path :=
  ⟨x.val ∘ stableLevyJ1ScaledTime T,stableLevy_isCadlag_scaled_time x.cadlag T⟩

theorem stableLevyLocalJ1Restriction_measurable (x : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalJ1Restriction x) := by
  apply stableLevyJ1Path_measurable_of_coordinates
  intro t
  apply (stableLevy_cadlag_half_line_measurable x.val x.cadlag).comp
  dsimp only [stableLevyJ1ScaledTime]
  fun_prop

def stableLevyLocalJ1DistanceIntegrand (x y : StableLevyLocalJ1Path) (T : ℝ≥0) : ℝ :=
  min 1 (dist (stableLevyLocalJ1Restriction x T) (stableLevyLocalJ1Restriction y T))

theorem stableLevyLocalJ1DistanceIntegrand_nonneg (x y : StableLevyLocalJ1Path) (T : ℝ≥0) :
    0 ≤ stableLevyLocalJ1DistanceIntegrand x y T := le_min (by norm_num) dist_nonneg

theorem stableLevyLocalJ1DistanceIntegrand_measurable (x y : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalJ1DistanceIntegrand x y) :=
  measurable_const.min ((stableLevyLocalJ1Restriction_measurable x).dist (stableLevyLocalJ1Restriction_measurable y))

theorem stableLevyLocalJ1DistanceIntegrand_integrable (x y : StableLevyLocalJ1Path) :
    Integrable (stableLevyLocalJ1DistanceIntegrand x y) stableLevyLocalJ1HorizonLaw := by
  apply (integrable_const (1 : ℝ)).mono' (stableLevyLocalJ1DistanceIntegrand_measurable x y).aestronglyMeasurable
  exact Eventually.of_forall (fun T => by
    rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyLocalJ1DistanceIntegrand_nonneg x y T)]
    exact min_le_left _ _)

def stableLevyLocalJ1Distance (x y : StableLevyLocalJ1Path) : ℝ :=
  ∫ T,stableLevyLocalJ1DistanceIntegrand x y T ∂stableLevyLocalJ1HorizonLaw

theorem stableLevyLocalJ1Distance_nonneg (x y : StableLevyLocalJ1Path) : 0 ≤ stableLevyLocalJ1Distance x y :=
  integral_nonneg (stableLevyLocalJ1DistanceIntegrand_nonneg x y)

theorem stableLevyLocalJ1Distance_self (x : StableLevyLocalJ1Path) : stableLevyLocalJ1Distance x x = 0 := by
  simp [stableLevyLocalJ1Distance,stableLevyLocalJ1DistanceIntegrand]

theorem stableLevyLocalJ1Distance_comm (x y : StableLevyLocalJ1Path) : stableLevyLocalJ1Distance x y = stableLevyLocalJ1Distance y x := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun T => by simp only [stableLevyLocalJ1DistanceIntegrand,dist_comm])

theorem stableLevy_bounded_metric_triangle {E : Type*} [PseudoMetricSpace E] (x y z : E) :
    min (1 : ℝ) (dist x z) ≤ min 1 (dist x y)+min 1 (dist y z) := by
  by_cases hxy : 1 ≤ dist x y
  · rw [min_eq_left hxy]
    exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (dist_nonneg (x := y) (y := z))])
  · by_cases hyz : 1 ≤ dist y z
    · rw [min_eq_left hyz]
      exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (dist_nonneg (x := x) (y := y))])
    · rw [min_eq_right (le_of_not_ge hxy),min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (dist_triangle x y z)

theorem stableLevyLocalJ1Distance_triangle (x y z : StableLevyLocalJ1Path) :
    stableLevyLocalJ1Distance x z ≤ stableLevyLocalJ1Distance x y+stableLevyLocalJ1Distance y z := by
  unfold stableLevyLocalJ1Distance
  rw [← integral_add (stableLevyLocalJ1DistanceIntegrand_integrable x y)
    (stableLevyLocalJ1DistanceIntegrand_integrable y z)]
  apply integral_mono (stableLevyLocalJ1DistanceIntegrand_integrable x z)
    ((stableLevyLocalJ1DistanceIntegrand_integrable x y).add (stableLevyLocalJ1DistanceIntegrand_integrable y z))
  intro T
  exact stableLevy_bounded_metric_triangle _ _ _

end ProSto.Basics
