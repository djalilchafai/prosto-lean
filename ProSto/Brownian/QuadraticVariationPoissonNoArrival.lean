import ProSto.Brownian.QuadraticVariationPoissonIncrementMoments
import ProSto.Brownian.BmvarUniformPartitions

/-! Actual partition sums on a positive-probability no-arrival event. These
are pathwise identities, not assumed QV failure or asymptotic contracts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem qvPoisson_no_arrival_probability (v : ℝ≥0) :
    qvPoissonProbability.real {ω | qvPoissonCount v ω=0}=Real.exp (-(v:ℝ)) := by
  have hh := (qvPoissonCount_hasLaw v).measure_eq (p := fun k : ℕ => k=0) (measurableSet_singleton 0)
  rw [measureReal_def,hh]
  change (poissonMeasure v).real {0}=Real.exp (-(v:ℝ))
  simpa using poissonMeasure_real_singleton v 0

theorem qvPoisson_count_zero_of_no_arrival (v t : ℝ≥0) (ht : t ≤ v)
    (ω : SourcePoissonGoodClock) (hω : qvPoissonCount v ω=0) : qvPoissonCount t ω=0 := by
  have hh := qvPoissonCount_mono ω ht
  change qvPoissonCount t ω ≤ qvPoissonCount v ω at hh
  rw [hω] at hh
  exact Nat.eq_zero_of_le_zero hh

theorem qvCompensatedPoisson_uniform_on_no_arrival
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (n : ℕ) (ω : SourcePoissonGoodClock)
    (hω : qvPoissonCount v.toNNReal ω=0) :
    brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal)
      (bmvarUniformPartition u v huv n) ω = (v-u)^2/(n+1) := by
  let δ := bmvarUniformPartition u v huv n
  have htime (i : ℕ) : (δ.point i).toNNReal ≤ v.toNNReal := by
    apply Real.toNNReal_le_toNNReal
    have h := δ.point_monotone
    by_cases hi : i ≤ δ.numSteps
    · exact (δ.point_in_interval i hi).2
    · rw [δ.point_after_last i (by omega)]
  have hz (i : ℕ) : qvPoissonCount (δ.point i).toNNReal ω=0 :=
    qvPoisson_count_zero_of_no_arrival _ _ (htime i) ω hω
  unfold brownianPartitionQuadraticVariation
  change (∑ i ∈ Finset.range δ.numSteps,
    |qvCompensatedPoisson (δ.point (i+1)).toNNReal ω-qvCompensatedPoisson (δ.point i).toNNReal ω|^2) = _
  have hs (i : ℕ) (hi : i ∈ Finset.range δ.numSteps) :
      |qvCompensatedPoisson (δ.point (i+1)).toNNReal ω-qvCompensatedPoisson (δ.point i).toNNReal ω|^2 =
      ((v-u)/(n+1))^2 := by
    simp only [qvCompensatedPoisson,hz,Nat.cast_zero,zero_sub,
      Real.coe_toNNReal _ (δ.point_nonneg hu _)]
    have he : -(δ.point (i+1))-(-(δ.point i)) = -(δ.point (i+1)-δ.point i) := by ring
    rw [he,abs_neg]
    have ht := bmvarUniformPoint_step u v n i (Finset.mem_range.mp hi)
    change bmvarUniformPoint u v n (i+1)-bmvarUniformPoint u v n i = _ at ht
    change |bmvarUniformPoint u v n (i+1)-bmvarUniformPoint u v n i|^2 = _
    rw [ht,abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl hs]
  simp only [δ,bmvarUniformPartition,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end ProSto.Brownian
