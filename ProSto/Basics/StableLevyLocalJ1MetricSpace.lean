import ProSto.Basics.StableLevyLocalJ1IntegralDistance

/-! The actual exponentially weighted finite-horizon J1 distance
separates half-line cadlag paths and gives a genuine metric. Positive
horizon tails and a zero-integral argument derive separation. Its
identification with the standard local J1 convergence criterion and
trajectory weak convergence remain separate obligations. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1Distance_eq_zero (x y : StableLevyLocalJ1Path)
    (h : stableLevyLocalJ1Distance x y = 0) : x = y := by
  have hAE : stableLevyLocalJ1DistanceIntegrand x y =ᵐ[stableLevyLocalJ1HorizonLaw] 0 :=
    (integral_eq_zero_iff_of_nonneg (stableLevyLocalJ1DistanceIntegrand_nonneg x y)
      (stableLevyLocalJ1DistanceIntegrand_integrable x y)).mp h
  have hNull : stableLevyLocalJ1HorizonLaw {T | stableLevyLocalJ1DistanceIntegrand x y T ≠ 0} = 0 := by
    simpa only [Pi.zero_apply] using ae_iff.mp hAE
  apply StableLevyLocalJ1Path.ext
  funext t
  have hex : ∃ H : ℝ≥0,t < H ∧ stableLevyLocalJ1DistanceIntegrand x y H = 0 := by
    by_contra hnone
    have hsub : Ioi t ⊆ {H | stableLevyLocalJ1DistanceIntegrand x y H ≠ 0} := by
      intro H hH heq
      exact hnone ⟨H,hH,heq⟩
    exact (ne_of_gt (stableLevyLocalJ1HorizonLaw_tail_pos t)) (measure_mono_null hsub hNull)
  obtain ⟨H,htH,hzero⟩ := hex
  have hdist : dist (stableLevyLocalJ1Restriction x H) (stableLevyLocalJ1Restriction y H) = 0 := by
    apply le_antisymm _ dist_nonneg
    by_contra hh
    have hp : 0 < dist (stableLevyLocalJ1Restriction x H) (stableLevyLocalJ1Restriction y H) := lt_of_not_ge hh
    have hm := lt_min (by norm_num : (0 : ℝ) < 1) hp
    change 0 < stableLevyLocalJ1DistanceIntegrand x y H at hm
    rw [hzero] at hm
    exact (lt_irrefl (0 : ℝ)) hm
  have hR := dist_eq_zero.mp hdist
  have hval := congrArg (fun q : StableLevyJ1Path => q.val (stableLevyLocalJ1UnitClamp H t)) hR
  change x.val (stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t)) =
    y.val (stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t)) at hval
  rw [stableLevyLocalJ1UnitClamp_scaled_eq H (lt_of_le_of_lt bot_le htH) t htH.le] at hval
  exact hval

instance stableLevyLocalJ1Path_metricSpace : MetricSpace StableLevyLocalJ1Path where
  dist := stableLevyLocalJ1Distance
  dist_self := stableLevyLocalJ1Distance_self
  dist_comm := stableLevyLocalJ1Distance_comm
  dist_triangle := stableLevyLocalJ1Distance_triangle
  eq_of_dist_eq_zero := stableLevyLocalJ1Distance_eq_zero _ _

instance stableLevyLocalJ1Path_measurableSpace : MeasurableSpace StableLevyLocalJ1Path := borel _
instance stableLevyLocalJ1Path_borelSpace : BorelSpace StableLevyLocalJ1Path := ⟨rfl⟩

theorem stableLevyLocalJ1Path_dist_le_one (x y : StableLevyLocalJ1Path) : dist x y ≤ 1 := by
  have hh := integral_mono (stableLevyLocalJ1DistanceIntegrand_integrable x y)
    (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ≥0 => (1 : ℝ)) stableLevyLocalJ1HorizonLaw)
    (fun T => min_le_left 1 (dist (stableLevyLocalJ1Restriction x T) (stableLevyLocalJ1Restriction y T)))
  change (∫ T,stableLevyLocalJ1DistanceIntegrand x y T ∂stableLevyLocalJ1HorizonLaw) ≤ 1
  simpa only [integral_const,probReal_univ,one_smul] using hh

end ProSto.Basics
