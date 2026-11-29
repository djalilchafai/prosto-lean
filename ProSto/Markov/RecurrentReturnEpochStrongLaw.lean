import ProSto.Markov.ActualSingletonReturnGaps
import ProSto.Markov.InvariantProbabilityReturnFormula
import ProSto.Martingales.IIDStrongLawReverseSourceTheorem

/-! Source `ergoret`: telescope actual return gaps, identify their actual
expectation and apply the source iid strong law in the finite-mean branch.
This stage does not assert the occupation-frequency endpoint. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Natural-valued epochs increase on every path with all returns finite. -/
theorem singletonReturnNat_monotone_of_finite (x : E) (ω : ℕ → E)
    (hgood : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t) :
    Monotone (fun k => singletonReturnNat x k ω) := by
  intro j k hjk
  change singletonReturnNat x j ω ≤ singletonReturnNat x k ω
  obtain ⟨s, hs⟩ := hgood j
  obtain ⟨t, ht⟩ := hgood k
  rw [singletonReturnNat_of_some x j s ω hs, singletonReturnNat_of_some x k t ω ht]
  have hh := actualSuccessiveSetReturnTime_monotone ({x} : Set E) ω hjk
  simp only [actualSuccessiveSetReturnTime, hs, ht] at hh
  exact_mod_cast hh

/-- The source telescoping sum, for actual inter-return lengths. -/
theorem singletonReturnGap_sum_eq_epoch (x : E) (ω : ℕ → E)
    (hgood : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t) (n : ℕ) :
    ∑ k ∈ Finset.range n, singletonReturnGap x k ω = singletonReturnNat x n ω := by
  have hmono := singletonReturnNat_monotone_of_finite x ω hgood
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, singletonReturnGap]
    exact Nat.add_sub_of_le (hmono (Nat.le_succ n))

/-- No infinite first return is lost when identifying the natural gap mean:
recurrence first proves that the fallback fiber has measure zero. -/
theorem singletonReturnGap_lintegral_eq_meanReturn
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) :
    (∫⁻ ω, (singletonReturnGap x 0 ω : ℝ≥0∞)
      ∂(canonicalSourceLawFrom K hK x).measure) = canonicalMeanReturnTime K hK x := by
  unfold canonicalMeanReturnTime
  apply lintegral_congr_ae
  filter_upwards [(sourceStateRecurrent_iff_actual_return K hK x).mp hrec] with ω hω
  obtain ⟨u, hu⟩ := (actualFirstReturn_isSome_iff x ω).mpr hω
  have hu' : actualFirstPositiveSetHit {x} ω = some u := by
    rwa [actualFirstPositiveSetHit_singleton]
  rw [singletonReturnGap_zero_of_hit x ω u hu', hu]
  rfl

theorem singletonReturnGapReal_measurable (x : E) (k : ℕ) :
    Measurable (fun ω => (singletonReturnGap x k ω : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (singletonReturnGap_measurable x k)

/-- Finite actual mean return implies ordinary integrability of the real
first gap, derived after its distribution and infinity handling. -/
theorem singletonReturnGapReal_integrable
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (hmean : canonicalMeanReturnTime K hK x < ⊤) :
    Integrable (fun ω => (singletonReturnGap x 0 ω : ℝ))
      (canonicalSourceLawFrom K hK x).measure := by
  refine ⟨(singletonReturnGapReal_measurable x 0).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => Nat.cast_nonneg _))).mpr
  simp only [ENNReal.ofReal_natCast]
  rwa [singletonReturnGap_lintegral_eq_meanReturn K hK x hrec]

theorem singletonReturnGapReal_integral_eq_meanReturn_toReal
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (hmean : canonicalMeanReturnTime K hK x < ⊤) :
    (∫ ω, (singletonReturnGap x 0 ω : ℝ) ∂(canonicalSourceLawFrom K hK x).measure) =
      (canonicalMeanReturnTime K hK x).toReal := by
  have he := ofReal_integral_eq_lintegral_ofReal
    (singletonReturnGapReal_integrable K hK x hrec hmean)
    (ae_of_all _ (fun ω => Nat.cast_nonneg (singletonReturnGap x 0 ω) (α := ℝ)))
  simp only [ENNReal.ofReal_natCast, singletonReturnGap_lintegral_eq_meanReturn K hK x hrec] at he
  have hnn : 0 ≤ ∫ ω, (singletonReturnGap x 0 ω : ℝ)
      ∂(canonicalSourceLawFrom K hK x).measure :=
    integral_nonneg (fun ω => Nat.cast_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal he

/-- Source iid SLLN applied to actual return differences; the finite epoch
average converges to the genuine original positive-return expectation. -/
theorem canonical_recurrent_returnEpoch_strongLaw_finiteMean
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (hmean : canonicalMeanReturnTime K hK x < ⊤) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => (singletonReturnNat x n ω : ℝ) / (n : ℝ)) atTop
        (𝓝 (canonicalMeanReturnTime K hK x).toReal) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  let Z : ℕ → (ℕ → E) → ℝ := fun k ω => singletonReturnGap x k ω
  have hi : iIndepFun Z (canonicalSourceLawFrom K hK x).measure :=
    (singletonReturnGap_iIndepFun K hK x hrec).comp
      (fun _ n => (n : ℝ)) (fun _ => measurable_of_countable _)
  have heq (k : ℕ) : IdentDistrib (Z k) (Z 0)
      (canonicalSourceLawFrom K hK x).measure (canonicalSourceLawFrom K hK x).measure :=
    (singletonReturnGap_identDistrib K hK x hrec k).comp (measurable_of_countable _)
  have hl := (ProSto.Martingales.iidStrongLaw_reverse_source Z
    (singletonReturnGapReal_measurable x) hi heq
    (singletonReturnGapReal_integrable K hK x hrec hmean)).1
  rw [singletonReturnGapReal_integral_eq_meanReturn_toReal K hK x hrec hmean] at hl
  filter_upwards [hl, canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω hgood
  have hs (n : ℕ) : (∑ k ∈ Finset.range n, Z k ω) = (singletonReturnNat x n ω : ℝ) := by
    change (∑ k ∈ Finset.range n, (singletonReturnGap x k ω : ℝ)) = _
    rw [← Nat.cast_sum, singletonReturnGap_sum_eq_epoch x ω (fun k => ⟨(hgood k).choose, (hgood k).choose_spec.1⟩)]
  simpa only [hs] using hω

end ProSto.Markov
