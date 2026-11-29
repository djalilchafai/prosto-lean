import ProSto.Markov.RecurrentReturnEpochStrongLaw
import ProSto.Markov.IIDNatInfiniteMeanStrongLaw
import ProSto.Markov.ReturnEpochFrequencySqueeze

/-! Source `ergoret`, recurrent branch from its root state. Both finite and
infinite actual return means are retained. Initial-state transport and the
transient branch are separate from this recurrent-root stage. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The source's infinite-mean return-epoch SLLN, by actual iid gaps and the
bounded-truncation extension of its integrable iid SLLN. -/
theorem canonical_recurrent_returnEpoch_strongLaw_infiniteMean
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (hmean : canonicalMeanReturnTime K hK x = ⊤) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => (singletonReturnNat x n ω : ℝ) / (n : ℝ)) atTop atTop := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have ht : (∫⁻ ω, (singletonReturnGap x 0 ω : ℝ≥0∞)
      ∂(canonicalSourceLawFrom K hK x).measure) = ⊤ := by
    rw [singletonReturnGap_lintegral_eq_meanReturn K hK x hrec, hmean]
  have hl := iidNat_infiniteMean_strongLaw (singletonReturnGap x)
    (singletonReturnGap_measurable x) (singletonReturnGap_iIndepFun K hK x hrec)
    (singletonReturnGap_identDistrib K hK x hrec) ht
  filter_upwards [hl, canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω hgood
  have hs (n : ℕ) : (∑ k ∈ Finset.range n, (singletonReturnGap x k ω : ℝ)) =
      (singletonReturnNat x n ω : ℝ) := by
    rw [← Nat.cast_sum, singletonReturnGap_sum_eq_epoch x ω (fun k => ⟨(hgood k).choose, (hgood k).choose_spec.1⟩)]
  simpa only [hs] using hω

/-- Original occupation frequency for a recurrent state under its own law;
no irreducibility, finite state space, positive recurrence or period premise. -/
theorem canonical_recurrent_state_occupation_frequency
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => (singletonVisitCount x ω n : ℝ) / (n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hz : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    exact ((canonicalSourceLawFrom K hK x).initial_atom x).trans
      (canonicalSourceLawFrom_initial_self K hK x)
  have hg := canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec
  by_cases hmean : canonicalMeanReturnTime K hK x < ⊤
  · have hslln := canonical_recurrent_returnEpoch_strongLaw_finiteMean K hK x hrec hmean
    filter_upwards [hz, hg, hslln] with ω hzero hgood hs
    have hfinite : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t :=
      fun k => ⟨(hgood k).choose, (hgood k).choose_spec.1⟩
    have hN := singletonVisitCount_tendsto_atTop x ω hzero hfinite
    have hb : ∀ᶠ n in atTop,
        singletonReturnNat x (singletonVisitCount x ω n-1) ω ≤ n ∧
          n ≤ singletonReturnNat x (singletonVisitCount x ω n) ω := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hh := singletonVisitCount_actualReturn_bounds x ω hzero hfinite n hn
      exact ⟨hh.1.le, hh.2⟩
    have hm0 : (canonicalMeanReturnTime K hK x).toReal ≠ 0 := by
      have hp : 0 < canonicalMeanReturnTime K hK x :=
        lt_of_lt_of_le zero_lt_one (one_le_canonicalMeanReturnTime K hK x)
      exact (ENNReal.toReal_pos hp.ne' hmean.ne).ne'
    simpa only [ENNReal.toReal_inv] using
      returnEpoch_frequency_squeeze_finite (fun k => singletonReturnNat x k ω)
        (singletonVisitCount x ω) hN hb _ hm0 hs
  · have htop : canonicalMeanReturnTime K hK x = ⊤ := top_unique (le_of_not_gt hmean)
    have hslln := canonical_recurrent_returnEpoch_strongLaw_infiniteMean K hK x hrec htop
    filter_upwards [hz, hg, hslln] with ω hzero hgood hs
    have hfinite : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t :=
      fun k => ⟨(hgood k).choose, (hgood k).choose_spec.1⟩
    have hN := singletonVisitCount_tendsto_atTop x ω hzero hfinite
    have hb : ∀ᶠ n in atTop,
        singletonReturnNat x (singletonVisitCount x ω n-1) ω ≤ n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (singletonVisitCount_actualReturn_bounds x ω hzero hfinite n hn).1.le
    simpa only [htop, ENNReal.inv_top, ENNReal.toReal_zero] using
      returnEpoch_frequency_squeeze_infinite (fun k => singletonReturnNat x k ω)
        (singletonVisitCount x ω) hN hb hs

end ProSto.Markov
