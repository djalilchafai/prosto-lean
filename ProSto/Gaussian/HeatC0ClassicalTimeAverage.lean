import ProSto.Gaussian.HeatC0ClassicalGraphInvariance

/-! Time-averaged actual heat orbits belong to the closed classical graph. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

def heatC0AveragingOperator (n : ℕ) (t : ℝ) : HeatC0Space n →L[ℝ] HeatC0Space n :=
  t⁻¹ • heatC0IntegratedOperator n t

@[simp] theorem heatC0AveragingOperator_apply (n : ℕ) (t : ℝ) (f : HeatC0Space n) :
    heatC0AveragingOperator n t f = t⁻¹ • heatC0IntegratedOperator n t f := rfl

theorem heatC0ClassicalGraph_timeAverage {n : ℕ} {f g : HeatC0Space n}
    (hp : (f,g) ∈ heatC0ClassicalCoreGraph n) (t : ℝ) (ht : 0 < t) :
    (heatC0AveragingOperator n t f,t⁻¹ • (heatC0RealOperator n t f-f)) ∈
      heatC0ClosedClassicalGraph n := by
  have hc : IsClosed (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
    rw [heatC0ClosedClassicalGraph_coe]
    exact isClosed_closure
  have hf := (heatC0RealOperator_strongContinuous n f).intervalIntegrable (μ := volume) (0:ℝ) t
  have hg := (heatC0RealOperator_strongContinuous n g).intervalIntegrable (μ := volume) (0:ℝ) t
  have hi := heatC0_integral_mem_closed_submodule (heatC0ClosedClassicalGraph n) hc
    (μ := volume.restrict (Set.Ioc (0:ℝ) t))
    (.of_forall fun s => heatC0ClassicalGraph_evolve hp (Real.toNNReal s)) (hf.1.prodMk hg.1)
  change (∫ s in Set.Ioc (0:ℝ) t, (heatC0RealOperator n s f,heatC0RealOperator n s g)) ∈
    heatC0ClosedClassicalGraph n at hi
  rw [integral_pair hf.1 hg.1,← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_of_le ht.le] at hi
  have hgen := heatC0ClassicalCoreGraph_subset_generatorGraph n hp
  have he := hgen.integral_orbit t ht.le
  rw [he] at hi
  exact (heatC0ClosedClassicalGraph n).smul_mem t⁻¹ hi

theorem heatC0_timeAverage_mem_closedClassicalGraph {n : ℕ} (f : HeatC0Space n)
    (t : ℝ) (ht : 0 < t) :
    (heatC0AveragingOperator n t f,t⁻¹ • (heatC0RealOperator n t f-f)) ∈
      heatC0ClosedClassicalGraph n := by
  have hc : IsClosed (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
    rw [heatC0ClosedClassicalGraph_coe]
    exact isClosed_closure
  have hmap : Continuous (fun h : HeatC0Space n =>
      (heatC0AveragingOperator n t h,t⁻¹ • (heatC0RealOperator n t h-h))) :=
    (heatC0AveragingOperator n t).continuous.prodMk
      (((heatC0RealOperator n t).continuous.sub continuous_id).const_smul t⁻¹)
  have hs : closure {h : HeatC0Space n | ContDiff ℝ ∞ (fun x => h x) ∧
      HasCompactSupport (fun x => h x)} ⊆
      {h | (heatC0AveragingOperator n t h,t⁻¹ • (heatC0RealOperator n t h-h)) ∈
        heatC0ClosedClassicalGraph n} := by
    apply closure_minimal ?_ (hc.preimage hmap)
    intro h hh
    have hcore := sourceHeatTestCore_of_smooth hh.1 hh.2
    apply heatC0ClassicalGraph_timeAverage (g := heatC0ClassicalHalfLaplacian hcore) ?_ t ht
    exact ⟨hh.1,hh.2,fun x => heatC0ClassicalHalfLaplacian_apply hcore x⟩
  rw [(heatC0ClassicalCore_dense n).closure_eq] at hs
  exact hs (Set.mem_univ f)

end ProSto.Gaussian
