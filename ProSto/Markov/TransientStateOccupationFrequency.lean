import ProSto.Markov.RecurrentStateOccupationFrequency
import ProSto.Markov.InvariantProbabilityPositiveRecurrence

/-! Source `ergoret`, transient branch: actual total occupation is finite
almost surely, while the actual positive return expectation is infinite. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem singletonVisitCount_le_total (x : E) (ω : ℕ → E) (n : ℕ) :
    (singletonVisitCount x ω n : ℝ≥0∞) ≤ pathVisitCount x ω := by
  unfold singletonVisitCount pathVisitCount
  push_cast
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    (ENNReal.sum_le_tsum (Finset.range n) (f := fun k => if ω k = x then (1 : ℝ≥0∞) else 0))

/-- Finite total occupation implies zero asymptotic frequency on each path. -/
theorem singletonVisitFrequency_zero_of_total_finite (x : E) (ω : ℕ → E)
    (ht : pathVisitCount x ω < ⊤) :
    Tendsto (fun n => (singletonVisitCount x ω n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hu : Tendsto (fun n : ℕ => (pathVisitCount x ω).toReal/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply Filter.Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh := ENNReal.toReal_mono ht.ne (singletonVisitCount_le_total x ω n)
    simpa only [ENNReal.toReal_natCast] using hh

/-- Transience excludes finite actual expected positive return, independently
of irreducibility or the starting law. -/
theorem canonicalMeanReturnTime_eq_top_of_transient
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (htrans : sourceStateTransient K hK x) : canonicalMeanReturnTime K hK x = ⊤ := by
  apply top_unique
  by_contra hn
  have hm : canonicalMeanReturnTime K hK x < ⊤ := lt_of_not_ge hn
  have hr := (sourceStateRecurrent_iff_actual_return K hK x).mpr
    (canonical_recurrentAt_of_meanReturnTime_lt_top K hK x hm)
  exact ((sourceStateTransient_iff_not_recurrent K hK x).mp htrans) hr

/-- Every transient target has zero asymptotic frequency from every starting
state. This is the source's branch where irreducibility is unnecessary. -/
theorem canonical_transient_state_occupation_frequency
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x y : E)
    (htrans : sourceStateTransient K hK x) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      Tendsto (fun n => (singletonVisitCount x ω n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
  have hzero : (canonicalSourceLawFrom K hK y).measure (pathInfiniteVisitsSet x) = 0 := by
    rw [(canonical_markovGH_source_theorem K hK).1 y x,
      (canonical_markovGH_source_theorem K hK).2.1 x htrans, mul_zero]
  have hae : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure, pathVisitCount x ω < ⊤ := by
    rw [ae_iff]
    simpa only [not_lt_top_iff, pathInfiniteVisitsSet] using hzero
  rw [canonicalMeanReturnTime_eq_top_of_transient K hK x htrans, ENNReal.inv_top, ENNReal.toReal_zero]
  filter_upwards [hae] with ω hω
  exact singletonVisitFrequency_zero_of_total_finite x ω hω

end ProSto.Markov
