import ProSto.Basics.StableLevyLocalM1IntegralDistance

/-! Physical-time local M1 on actual half-line cadlag paths is a genuine
metric. Positive horizon tails and genuine finite M1 separation derive
whole-path separation, without a coordinate or graph-law contract. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalM1_zero_horizon_restriction (x y : StableLevyLocalJ1Path) (H : ℝ≥0) (hH : 0 < H)
    (hz : stableLevyLocalM1PhysicalHorizonDistance x y H = 0) :
    stableLevyLocalJ1Restriction x H = stableLevyLocalJ1Restriction y H := by
  have hHR : (H : ℝ) ≠ 0 := ne_of_gt hH
  have hd : dist (stableLevyLocalM1PhysicalRestriction x H) (stableLevyLocalM1PhysicalRestriction y H) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hHR
  have he := congrArg StableLevyM1Path.path (dist_eq_zero.mp hd)
  apply StableLevyJ1Path.ext
  funext t
  have hv := congrArg (fun q : StableLevyJ1Path => q.val t) he
  change (H : ℝ)⁻¹*(stableLevyLocalJ1Restriction x H).val t =
    (H : ℝ)⁻¹*(stableLevyLocalJ1Restriction y H).val t at hv
  exact mul_left_cancel₀ (inv_ne_zero hHR) hv

theorem stableLevyLocalM1Distance_eq_zero (x y : StableLevyLocalJ1Path)
    (h : stableLevyLocalM1Distance x y = 0) : x = y := by
  have hAE : stableLevyLocalM1Integrand x y =ᵐ[stableLevyLocalJ1HorizonLaw] 0 :=
    (integral_eq_zero_iff_of_nonneg (stableLevyLocalM1Integrand_nonneg x y)
      (stableLevyLocalM1Integrand_integrable x y)).mp h
  have hNull : stableLevyLocalJ1HorizonLaw {H | stableLevyLocalM1Integrand x y H ≠ 0} = 0 := by
    simpa only [Pi.zero_apply] using ae_iff.mp hAE
  apply StableLevyLocalJ1Path.ext
  funext t
  have hex : ∃ H : ℝ≥0,t < H ∧ stableLevyLocalM1Integrand x y H = 0 := by
    by_contra hnone
    have hsub : Ioi t ⊆ {H | stableLevyLocalM1Integrand x y H ≠ 0} :=
      fun H hH heq => hnone ⟨H,hH,heq⟩
    exact (ne_of_gt (stableLevyLocalJ1HorizonLaw_tail_pos t)) (measure_mono_null hsub hNull)
  obtain ⟨H,htH,hzero⟩ := hex
  have hd : stableLevyLocalM1PhysicalHorizonDistance x y H = 0 := by
    have hp := stableLevyLocalM1PhysicalHorizonDistance_nonneg x y H
    by_contra hne
    have hm : 0 < stableLevyLocalM1Integrand x y H :=
      lt_min (by norm_num) (lt_of_le_of_ne hp (Ne.symm hne))
    rw [hzero] at hm
    exact (lt_irrefl (0 : ℝ)) hm
  have he := stableLevyLocalM1_zero_horizon_restriction x y H (lt_of_le_of_lt bot_le htH) hd
  have hv := congrArg (fun q : StableLevyJ1Path => q.val (stableLevyLocalJ1UnitClamp H t)) he
  change x.val (stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t)) =
    y.val (stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t)) at hv
  rw [stableLevyLocalJ1UnitClamp_scaled_eq H (lt_of_le_of_lt bot_le htH) t htH.le] at hv
  exact hv

structure StableLevyLocalM1Path where
  path : StableLevyLocalJ1Path

@[ext] theorem StableLevyLocalM1Path.ext {x y : StableLevyLocalM1Path} (h : x.path = y.path) : x = y := by
  cases x;cases y;cases h;rfl

instance stableLevyLocalM1Path_metricSpace : MetricSpace StableLevyLocalM1Path where
  dist x y := stableLevyLocalM1Distance x.path y.path
  dist_self x := stableLevyLocalM1Distance_self x.path
  dist_comm x y := stableLevyLocalM1Distance_comm x.path y.path
  dist_triangle x y z := stableLevyLocalM1Distance_triangle x.path y.path z.path
  eq_of_dist_eq_zero := fun h => StableLevyLocalM1Path.ext (stableLevyLocalM1Distance_eq_zero _ _ h)

instance : MeasurableSpace StableLevyLocalM1Path := borel _
instance : BorelSpace StableLevyLocalM1Path := ⟨rfl⟩

def stableLevyLocalM1PathOfJ1 (x : StableLevyPhysicalLocalJ1Path) : StableLevyLocalM1Path := ⟨x.path⟩

theorem stableLevyLocalM1PathOfJ1_lipschitz : LipschitzWith 1 stableLevyLocalM1PathOfJ1 := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change stableLevyLocalM1Distance x.path y.path ≤ (1 : ℝ)*stableLevyLocalJ1PhysicalDistance x.path y.path
  simpa only [one_mul] using stableLevyLocalM1Distance_le_J1 x.path y.path

theorem stableLevyLocalM1PathOfJ1_continuous : Continuous stableLevyLocalM1PathOfJ1 := stableLevyLocalM1PathOfJ1_lipschitz.continuous

instance stableLevyLocalM1Path_separableSpace : TopologicalSpace.SeparableSpace StableLevyLocalM1Path :=
  (show Surjective stableLevyLocalM1PathOfJ1 from fun x => ⟨⟨x.path⟩,rfl⟩).denseRange.separableSpace
    stableLevyLocalM1PathOfJ1_continuous

end ProSto.Basics
