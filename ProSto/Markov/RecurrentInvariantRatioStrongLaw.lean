import ProSto.Markov.InvariantMeasureReturnReward

/-! Source `lgn-markov` (i): cancel the common original visit count in the
two signed per-visit limits, then use the countable initial-state partition.
All measures here are the actual source measures, finite on singletons and
nonzero; total mass may be infinite and g need not be positive. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem source_integral_eq_weighted_tsum (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) :
    (∫ y, f y ∂μ) = ∑' y, f y * (μ {y}).toReal := by
  simpa only [Measure.real, smul_eq_mul, mul_comm] using integral_countable hf

theorem real_normalized_ratio_cancel (a b c : ℝ) (hc : c ≠ 0) :
    (a/c)/(b/c) = a/b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

/-- Source ratio theorem from each fixed initial state, derived from the two
excursion reward SLLNs. Its denominator may be signed and vanish at early n. -/
theorem canonical_recurrent_invariant_ratio_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f g : E → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : (∫ y, g y ∂μ) ≠ 0) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f n ω / pathRewardSum g n ω) atTop
        (𝓝 ((∫ y, f y ∂μ)/(∫ y, g y ∂μ))) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hpos := invariantENNWeight_pos_of_irreducible K (fun y => μ {y}) hInv
    (sourceMeasure_has_positive_atom μ hne) hirr x
  have hcr : (μ {x}).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' (hfinite x)).ne'
  have hc : (μ {x}).toReal⁻¹ ≠ 0 := inv_ne_zero hcr
  have hp := canonical_invariant_reward_per_visit_strongLaw K hK hirr μ hfinite hne hInv x hrec f hf
  have hq := canonical_invariant_reward_per_visit_strongLaw K hK hirr μ hfinite hne hInv x hrec g hg
  have hz : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    exact ((canonicalSourceLawFrom K hK x).initial_atom x).trans (canonicalSourceLawFrom_initial_self K hK x)
  filter_upwards [hp, hq, hz] with ω hωp hωq hzero
  have hh := hωp.div hωq (mul_ne_zero hc hg0)
  have he : (fun n => (pathRewardSum f n ω/(singletonVisitCount x ω n : ℝ)) /
      (pathRewardSum g n ω/(singletonVisitCount x ω n : ℝ))) =ᶠ[atTop]
      fun n => pathRewardSum f n ω / pathRewardSum g n ω := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hv := singletonVisitCount_eq_one_add x ω hzero n hn
    have hn0 : (singletonVisitCount x ω n : ℝ) ≠ 0 := by
      exact_mod_cast (show singletonVisitCount x ω n ≠ 0 by omega)
    exact real_normalized_ratio_cancel _ _ _ hn0
  have hlimit : ((μ {x}).toReal⁻¹ * ∫ y, f y ∂μ) /
      ((μ {x}).toReal⁻¹ * ∫ y, g y ∂μ) = (∫ y, f y ∂μ)/(∫ y, g y ∂μ) := by
    field_simp [hcr, hg0]
  simpa only [hlimit] using hh.congr' he

/-- Original clause (i), on arbitrary original Ω and with arbitrary initial
law. Its state-space integrals equal the literal source weighted sums. -/
theorem sourceMarkov_recurrent_invariant_ratio_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hrec : ∀ x, sourceStateRecurrent S.transition S.transition_row_sum x)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (f g : E → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : (∫ y, g y ∂μ) ≠ 0) :
    (∀ᵐ ω ∂S.measure,
      Tendsto (fun n => pathRewardSum f n (S.trajectory ω) / pathRewardSum g n (S.trajectory ω)) atTop
        (𝓝 ((∫ y, f y ∂μ)/(∫ y, g y ∂μ)))) ∧
    (∫ y, f y ∂μ)/(∫ y, g y ∂μ) =
      (∑' y, f y * (μ {y}).toReal)/(∑' y, g y * (μ {y}).toReal) := by
  constructor
  · obtain ⟨x, _⟩ := sourceMeasure_has_positive_atom μ hne
    refine sourceMarkov_ae_of_canonical_all_starts S x
      (fun η => Tendsto (fun n => pathRewardSum f n η / pathRewardSum g n η) atTop
        (𝓝 ((∫ y, f y ∂μ)/(∫ y, g y ∂μ)))) ?_
    intro y
    exact canonical_recurrent_invariant_ratio_strongLaw S.transition S.transition_row_sum hirr μ hfinite hne hInv y (hrec y) f g hf hg hg0
  · rw [source_integral_eq_weighted_tsum μ f hf, source_integral_eq_weighted_tsum μ g hg]

end ProSto.Markov
