import ProSto.Markov.SourceErgodicTimeAndSpace
import ProSto.Appendices.SourceTotalVariationConvergence

/-! The probability measure averaging the first n observed Dirac masses. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- At zero we choose the initial Dirac mass to extend the positive-index sequence. -/
def pathEmpiricalMeasure (w : ℕ → E) (n : ℕ) : Measure E :=
  if n = 0 then Measure.dirac (w 0) else
    (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (w k)

instance (w : ℕ → E) (n : ℕ) : IsProbabilityMeasure (pathEmpiricalMeasure w n) := by
  refine ⟨?_⟩
  by_cases hn : n = 0
  · simp [pathEmpiricalMeasure,hn]
  · simp [pathEmpiricalMeasure,hn,Measure.finsetSum_apply,ENNReal.inv_mul_cancel, Nat.cast_ne_zero.mpr hn]

omit [Countable E] [DecidableEq E] in
theorem ergodic_empirical_measure_integral (w : ℕ → E) (n : ℕ) (hn : 0 < n) (f : E → ℝ) :
    pathEmpiricalMeasure w n = (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (w k) ∧
    (∫ z, f z ∂pathEmpiricalMeasure w n) = pathRewardSum f n w / n := by
  refine ⟨ite_eq_right hn.ne',?_⟩
  simp only [pathEmpiricalMeasure,ite_eq_right hn.ne', integral_smul_measure]
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (f:=f) (a:=w i) (by simp))]
  simp [pathRewardSum,div_eq_inv_mul]

theorem ergodic_empirical_integral_measurable (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (n : ℕ) (hn : 0 < n) :
    Measurable fun ω => ∫ z, f z ∂pathEmpiricalMeasure (S.trajectory ω) n := by
  simp only [(ergodic_empirical_measure_integral _ n hn f).2,pathRewardSum]
  exact (Finset.measurable_fun_sum _ (fun k _ => (measurable_of_countable f).comp
    (sourceMarkovProcess_coordinate_measurable S k))).div_const _

theorem ergodic_empirical_measure_weak [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]
    (S : SourceMarkovProcess Ω E) (hi : ∀ a b, sourceKernelLeads S.transition a b)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight S.transition (fun z => μ {z})) :
    ∀ᵐ ω ∂S.measure, Tendsto (fun n => (pathEmpiricalMeasure (S.trajectory ω) n).toProbabilityMeasure)
      atTop (𝓝 μ.toProbabilityMeasure) := by
  have freq (x : E) := ((ergodic_time_space_identity S hi μ hμ (fun _ => 0) (by simp)).2.2.2 x).2.2
  filter_upwards [ae_all_iff.mpr freq] with ω hω
  let p := pathEmpiricalMeasure (S.trajectory ω)
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak μ p).mp
  apply (ProSto.Appendices.sourceTotalVariation_convergence_three μ p).1.mpr
  intro x
  apply (hω x).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := (ergodic_empirical_measure_integral (S.trajectory ω) n hn
    (({x} : Set E).indicator (fun _ => (1:ℝ)))).2
  rw [integral_indicator (measurableSet_singleton x)] at hh
  simpa [p,pathRewardSum,singletonVisitCount,Set.indicator_apply,measureReal_def] using hh.symm

end ProSto.Markov
