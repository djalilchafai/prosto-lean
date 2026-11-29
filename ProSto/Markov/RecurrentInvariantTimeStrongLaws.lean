import ProSto.Markov.RecurrentInvariantRatioStrongLaw

/-! Source `lgn-markov` (ii),(iii): null means give zero after multiplying
the source per-visit law by the original visit frequency; a probability
invariant measure gives the positive case by (i) with g=1. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The printed alternative proof of (ii), valid for signed integrable f. -/
theorem canonical_null_invariant_time_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) (hnull : canonicalMeanReturnTime K hK x = ⊤)
    (f : E → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f n ω/(n : ℝ)) atTop (𝓝 0) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hp := canonical_invariant_reward_per_visit_strongLaw K hK hirr μ hfinite hne hInv x hrec f hf
  have hq := canonical_recurrent_state_occupation_frequency K hK x hrec
  rw [hnull, ENNReal.inv_top, ENNReal.toReal_zero] at hq
  have hz : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
    apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
    exact ((canonicalSourceLawFrom K hK x).initial_atom x).trans (canonicalSourceLawFrom_initial_self K hK x)
  filter_upwards [hp, hq, hz] with ω hωp hωq hzero
  have hh := hωp.mul hωq
  have he : (fun n => (pathRewardSum f n ω/(singletonVisitCount x ω n : ℝ)) *
      ((singletonVisitCount x ω n : ℝ)/(n : ℝ))) =ᶠ[atTop]
      fun n => pathRewardSum f n ω/(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hv := singletonVisitCount_eq_one_add x ω hzero n hn
    have hn0 : (singletonVisitCount x ω n : ℝ) ≠ 0 := by
      exact_mod_cast (show singletonVisitCount x ω n ≠ 0 by omega)
    exact div_mul_div_cancel₀ hn0
  simpa only [mul_zero] using hh.congr' he

/-- Original null case on any source process, without a finite total invariant
mass or an integrable excursion-length premise. -/
theorem sourceMarkov_null_invariant_time_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hrec : ∀ x, sourceStateRecurrent S.transition S.transition_row_sum x)
    (hnull : ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x = ⊤)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (f : E → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂S.measure, Tendsto (fun n => pathRewardSum f n (S.trajectory ω)/(n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨x, _⟩ := sourceMeasure_has_positive_atom μ hne
  refine sourceMarkov_ae_of_canonical_all_starts S x
    (fun η => Tendsto (fun n => pathRewardSum f n η/(n : ℝ)) atTop (𝓝 0)) ?_
  intro y
  exact canonical_null_invariant_time_strongLaw S.transition S.transition_row_sum hirr μ hfinite hne hInv y (hrec y) (hnull y) f hf

/-- Original positive case by the preceding ratio theorem with g identically
one. The invariant probability supplies exactly its needed integrability. -/
theorem sourceMarkov_probability_invariant_time_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hrec : ∀ x, sourceStateRecurrent S.transition S.transition_row_sum x)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (f : E → ℝ) (hf : Integrable f μ) :
    (∀ᵐ ω ∂S.measure, Tendsto (fun n => pathRewardSum f n (S.trajectory ω)/(n : ℝ)) atTop
      (𝓝 (∫ y, f y ∂μ))) ∧
    (∫ y, f y ∂μ) = ∑' y, f y * (μ {y}).toReal := by
  letI := hprob
  have hfinite : ∀ y, μ {y} ≠ ⊤ := fun y => measure_ne_top μ {y}
  have hne : μ ≠ 0 := by
    intro hz
    have hu : μ Set.univ = 1 := measure_univ
    rw [hz] at hu
    simpa using hu
  have hh := (sourceMarkov_recurrent_invariant_ratio_strongLaw S hirr hrec μ hfinite hne hInv
    f (fun _ => 1) hf (integrable_const 1) (by simp)).1
  refine ⟨?_, source_integral_eq_weighted_tsum μ f hf⟩
  simpa [pathRewardSum] using hh

end ProSto.Markov
