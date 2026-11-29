import ProSto.Basics.StableLevyLocalJ1IntegralComparison

/-! Physical-time finite-horizon J1 distance. Scaling values by 1/H
and multiplying the unit-interval J1 distance by H scales the clock
error to physical time while leaving the value error unchanged. Zero
horizon is totalized to zero. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1PhysicalRestriction (x : StableLevyLocalJ1Path) (H : ℝ≥0) : StableLevyJ1Path :=
  stableLevyJ1Scale ((H : ℝ)⁻¹) (stableLevyLocalJ1Restriction x H)

def stableLevyLocalJ1PhysicalHorizonDistance (x y : StableLevyLocalJ1Path) (H : ℝ≥0) : ℝ :=
  (H : ℝ)*dist (stableLevyLocalJ1PhysicalRestriction x H) (stableLevyLocalJ1PhysicalRestriction y H)

theorem stableLevyLocalJ1PhysicalRestriction_measurable (x : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalJ1PhysicalRestriction x) := by
  apply stableLevyJ1Path_measurable_of_coordinates
  intro t
  change Measurable (fun H : ℝ≥0 => (H : ℝ)⁻¹*x.val (stableLevyJ1ScaledTime H t))
  apply Measurable.mul (show Measurable (fun H : ℝ≥0 => (H : ℝ)⁻¹) by fun_prop)
  exact (stableLevy_cadlag_half_line_measurable x.val x.cadlag).comp (by
    dsimp only [stableLevyJ1ScaledTime];fun_prop)

theorem stableLevyLocalJ1PhysicalHorizonDistance_measurable (x y : StableLevyLocalJ1Path) :
    Measurable (stableLevyLocalJ1PhysicalHorizonDistance x y) :=
  (show Measurable (fun H : ℝ≥0 => (H : ℝ)) by fun_prop).mul
    ((stableLevyLocalJ1PhysicalRestriction_measurable x).dist
    (stableLevyLocalJ1PhysicalRestriction_measurable y))

theorem stableLevyLocalJ1PhysicalHorizonDistance_nonneg (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    0 ≤ stableLevyLocalJ1PhysicalHorizonDistance x y H := mul_nonneg H.property dist_nonneg

theorem stableLevyLocalJ1PhysicalHorizonDistance_upper (x y : StableLevyLocalJ1Path) (H : ℝ≥0) :
    stableLevyLocalJ1PhysicalHorizonDistance x y H ≤
      ((H : ℝ)*max 1 |(H : ℝ)⁻¹|)*dist (stableLevyLocalJ1Restriction x H) (stableLevyLocalJ1Restriction y H) := by
  exact (mul_le_mul_of_nonneg_left (stableLevyJ1Scale_dist_bound ((H : ℝ)⁻¹) _ _) H.property).trans_eq (mul_assoc _ _ _).symm

theorem stableLevyLocalJ1PhysicalHorizonDistance_lower (x y : StableLevyLocalJ1Path) (H : ℝ≥0) (hH : 0 < H) :
    dist (stableLevyLocalJ1Restriction x H) (stableLevyLocalJ1Restriction y H) ≤
      (max 1 (H : ℝ)/(H : ℝ))*stableLevyLocalJ1PhysicalHorizonDistance x y H := by
  have he (z : StableLevyJ1Path) : stableLevyJ1Scale (H : ℝ) (stableLevyJ1Scale ((H : ℝ)⁻¹) z) = z := by
    apply StableLevyJ1Path.ext
    funext t
    change (H : ℝ)*((H : ℝ)⁻¹*z.val t) = z.val t
    rw [← mul_assoc,mul_inv_cancel₀ (show (H : ℝ) ≠ 0 from ne_of_gt hH),one_mul]
  have hh := stableLevyJ1Scale_dist_bound (H : ℝ) (stableLevyLocalJ1PhysicalRestriction x H)
    (stableLevyLocalJ1PhysicalRestriction y H)
  have habs : |(H : ℝ)| = (H : ℝ) := abs_of_nonneg H.property
  simp only [stableLevyLocalJ1PhysicalRestriction,he,habs] at hh
  apply hh.trans_eq
  unfold stableLevyLocalJ1PhysicalHorizonDistance
  rw [← mul_assoc,div_mul_cancel₀ _ (show (H : ℝ) ≠ 0 from ne_of_gt hH)]
  rfl

theorem stableLevy_min_one_comparison (a b C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ C*a) :
    min 1 b ≤ max 1 C*min 1 a := by
  by_cases hsmall : a ≤ 1
  · rw [min_eq_right hsmall]
    exact (min_le_right _ _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha))
  · rw [min_eq_left (le_of_not_ge hsmall),mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

end ProSto.Basics
