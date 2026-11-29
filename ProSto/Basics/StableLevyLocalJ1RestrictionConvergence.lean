import ProSto.Basics.StableLevyLocalJ1MetricSpace

/-! Actual finite-horizon convergence at almost every horizon implies
convergence for the derived integral local J1 metric. In particular,
convergence at all continuity horizons of the target is sufficient;
the countable exceptional horizon set is proved null. No converse or
trajectory weak limit is asserted in this prerequisite. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1Path_tendsto_of_ae_restrictions (x : ℕ → StableLevyLocalJ1Path) (y : StableLevyLocalJ1Path)
    (h : ∀ᵐ T ∂stableLevyLocalJ1HorizonLaw,Tendsto (fun n => stableLevyLocalJ1Restriction (x n) T) atTop
      (𝓝 (stableLevyLocalJ1Restriction y T))) : Tendsto x atTop (𝓝 y) := by
  have hp : ∀ᵐ T ∂stableLevyLocalJ1HorizonLaw,Tendsto (fun n => stableLevyLocalJ1DistanceIntegrand (x n) y T) atTop (𝓝 0) := by
    filter_upwards [h] with T hT
    have hd := hT.dist (tendsto_const_nhds (x := stableLevyLocalJ1Restriction y T))
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).min hd
    simpa only [stableLevyLocalJ1DistanceIntegrand,dist_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hm
  have hi := tendsto_integral_of_dominated_convergence (fun _ : ℝ≥0 => (1 : ℝ))
    (fun n => (stableLevyLocalJ1DistanceIntegrand_measurable (x n) y).aestronglyMeasurable)
    (integrable_const 1 : Integrable (fun _ : ℝ≥0 => (1 : ℝ)) stableLevyLocalJ1HorizonLaw)
    (fun n => Eventually.of_forall (fun T => show ‖stableLevyLocalJ1DistanceIntegrand (x n) y T‖ ≤ 1 from by
      rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyLocalJ1DistanceIntegrand_nonneg (x n) y T)]
      exact min_le_left _ _)) hp
  have hd : Tendsto (fun n => dist (x n) y) atTop (𝓝 0) := by
    change Tendsto (fun n => ∫ T,stableLevyLocalJ1DistanceIntegrand (x n) y T ∂stableLevyLocalJ1HorizonLaw) atTop (𝓝 0)
    simpa only [integral_zero] using hi
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (tendsto_order.mp hd).2 ε hε

theorem stableLevyLocalJ1Path_tendsto_of_continuity_restrictions
    (x : ℕ → StableLevyLocalJ1Path) (y : StableLevyLocalJ1Path)
    (h : ∀ T : ℝ≥0,ContinuousAt y.val T →
      Tendsto (fun n => stableLevyLocalJ1Restriction (x n) T) atTop (𝓝 (stableLevyLocalJ1Restriction y T))) :
    Tendsto x atTop (𝓝 y) := by
  apply stableLevyLocalJ1Path_tendsto_of_ae_restrictions x y
  have hc := (stableLevy_cadlag_half_line_countable_discontinuities y.val y.cadlag).ae_notMem stableLevyLocalJ1HorizonLaw
  filter_upwards [hc] with T hT
  exact h T (not_not.mp hT)

end ProSto.Basics
