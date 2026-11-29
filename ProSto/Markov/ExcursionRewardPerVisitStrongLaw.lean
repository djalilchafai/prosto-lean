import ProSto.Markov.SingletonExcursionRewardExpectation

/-! Source `lgn-markov`: source iid SLLN at excursion endpoints, nonnegative
adjacent-return squeeze, then positive/negative decomposition. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem pathRewardSum_monotone (f : E → ℝ) (hf : ∀ y, 0 ≤ f y) (ω : ℕ → E) :
    Monotone (fun n => pathRewardSum f n ω) := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun i _ _ => hf (ω i))

/-- The source iid strong law at actual excursion endpoints. -/
theorem canonical_nonnegative_reward_epoch_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hInt : Integrable f (returnOccupationMeasure K hK x)) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f (singletonReturnNat x n ω) ω / (n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂returnOccupationMeasure K hK x)) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hl := (ProSto.Martingales.iidStrongLaw_reverse_source (singletonExcursionReward x f)
    (singletonExcursionReward_measurable x f)
    (singletonExcursionReward_iIndepFun K hK x hrec f)
    (singletonExcursionReward_identDistrib K hK x hrec f)
    (singletonExcursionReward_zero_integrable_nonneg K hK x hrec f hf hInt)).1
  rw [singletonExcursionReward_zero_integral_nonneg K hK x hrec f hf hInt] at hl
  filter_upwards [hl, canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω hgood
  have hs (n : ℕ) : (∑ k ∈ Finset.range n, singletonExcursionReward x f k ω) =
      pathRewardSum f (singletonReturnNat x n ω) ω := by
    obtain ⟨t, ht, _⟩ := hgood n
    rw [singletonExcursionReward_sum, singletonStoppedReward_of_some x f n t ω ht,
      singletonReturnNat_of_some x n t ω ht]
  simpa only [hs] using hω

/-- Literal nonnegative reward squeeze at T_(N_n-1) and T_(N_n). -/
theorem canonical_nonnegative_reward_per_visit_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hInt : Integrable f (returnOccupationMeasure K hK x)) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f n ω / (singletonVisitCount x ω n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂returnOccupationMeasure K hK x)) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hz : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    exact ((canonicalSourceLawFrom K hK x).initial_atom x).trans (canonicalSourceLawFrom_initial_self K hK x)
  have hl := canonical_nonnegative_reward_epoch_strongLaw K hK x hrec f hf hInt
  filter_upwards [hl, hz, canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω hzero hgood
  have hfinite : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t :=
    fun k => ⟨(hgood k).choose, (hgood k).choose_spec.1⟩
  let N := singletonVisitCount x ω
  have hN : Tendsto N atTop atTop := singletonVisitCount_tendsto_atTop x ω hzero hfinite
  have hp := (tendsto_sub_atTop_nat 1).comp hN
  have hlo := (hω.comp hp).mul (returnCount_predecessor_ratio N hN)
  have hup := hω.comp hN
  have he : (fun n => (pathRewardSum f (singletonReturnNat x (N n-1) ω) ω / ((N n-1 : ℕ) : ℝ)) *
      (((N n-1 : ℕ) : ℝ)/(N n : ℝ))) =ᶠ[atTop]
      fun n => pathRewardSum f (singletonReturnNat x (N n-1) ω) ω / (N n : ℝ) := by
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hnp : ((N n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N n-1 ≠ 0 by omega)
    field_simp
  have hlow : Tendsto (fun n => pathRewardSum f (singletonReturnNat x (N n-1) ω) ω / (N n : ℝ))
      atTop (𝓝 (∫ y, f y ∂returnOccupationMeasure K hK x)) := by
    simpa using hlo.congr' he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := (singletonVisitCount_actualReturn_bounds x ω hzero hfinite n hn).1.le
    exact div_le_div_of_nonneg_right (pathRewardSum_monotone f hf ω hb) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := (singletonVisitCount_actualReturn_bounds x ω hzero hfinite n hn).2
    exact div_le_div_of_nonneg_right (pathRewardSum_monotone f hf ω hb) (Nat.cast_nonneg _)

/-- The exact source extension f=f⁺−f⁻. No sign condition remains. -/
theorem canonical_reward_per_visit_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ)
    (hInt : Integrable f (returnOccupationMeasure K hK x)) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f n ω / (singletonVisitCount x ω n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂returnOccupationMeasure K hK x)) := by
  let fp : E → ℝ := fun y => max (f y) 0
  let fm : E → ℝ := fun y => max (-f y) 0
  have hfp : Integrable fp (returnOccupationMeasure K hK x) := hInt.pos_part
  have hfm : Integrable fm (returnOccupationMeasure K hK x) := hInt.neg_part
  have hsplit : f = fp-fm := by
    funext y
    change f y = max (f y) 0 - max (-f y) 0
    by_cases hy : 0 ≤ f y
    · simp [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    · have hn : f y ≤ 0 := le_of_not_ge hy
      simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  have hp := canonical_nonnegative_reward_per_visit_strongLaw K hK x hrec fp (fun y => le_max_right _ _) hfp
  have hm := canonical_nonnegative_reward_per_visit_strongLaw K hK x hrec fm (fun y => le_max_right _ _) hfm
  have hint : (∫ y, f y ∂returnOccupationMeasure K hK x) =
      (∫ y, fp y ∂returnOccupationMeasure K hK x) - ∫ y, fm y ∂returnOccupationMeasure K hK x := by
    rw [hsplit]
    exact integral_sub hfp hfm
  filter_upwards [hp, hm] with ω hωp hωm
  have hpath (n : ℕ) : pathRewardSum f n ω = pathRewardSum fp n ω - pathRewardSum fm n ω := by
    simp only [pathRewardSum, hsplit, Pi.sub_apply, Finset.sum_sub_distrib]
  simpa only [hint, hpath, sub_div] using hωp.sub hωm

end ProSto.Markov
