import ProSto.Basics.StableLevyCoupledProkhorovBound
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Varying-space metric couplings transfer genuine weak limits. The
proved Levy-Prokhorov bound and its weak-topology identification on a
separable metric space replace any normed-vector or fixed-space shortcut. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_distribution_coupled_metric_transfer {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X Y : ℕ → Ω → E) (Z : Ξ → E) (hXZ : TendstoInDistribution X atTop Z P Q)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (hbad : ∀ r : ℝ,0 < r → Tendsto (fun n => (P n) {ω | r < dist (X n ω) (Y n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P Q := by
  let LPX : ℕ → LevyProkhorov (ProbabilityMeasure E) := fun n => LevyProkhorov.ofMeasure (⟨(P n).map (X n),inferInstance⟩ : ProbabilityMeasure E)
  let LPY : ℕ → LevyProkhorov (ProbabilityMeasure E) := fun n => LevyProkhorov.ofMeasure (⟨(P n).map (Y n),inferInstance⟩ : ProbabilityMeasure E)
  let LPZ : LevyProkhorov (ProbabilityMeasure E) := LevyProkhorov.ofMeasure (⟨Q.map Z,inferInstance⟩ : ProbabilityMeasure E)
  have hx : Tendsto LPX atTop (𝓝 LPZ) := by
    exact LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hXZ.tendsto
  have hdist : Tendsto (fun n => dist (LPX n) (LPY n)) atTop (𝓝 0) := by
    exact stableLevy_coupled_levyProkhorovDist_tendsto_zero P X Y hX hY hbad
  have hy : Tendsto LPY atTop (𝓝 LPZ) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hx) (ε/2) (by positivity),
      (tendsto_order.mp hdist).2 (ε/2) (by positivity)] with n hnX hnD
    have hh := dist_triangle (LPY n) (LPX n) LPZ
    rw [dist_comm (LPY n) (LPX n)] at hh
    linarith
  constructor
  · intro n
    exact (hY n).aemeasurable
  · exact hXZ.aemeasurable_limit
  · exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hy

end ProSto.Basics
