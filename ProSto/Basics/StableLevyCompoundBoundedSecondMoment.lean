import ProSto.Basics.StableLevyCompoundBoundedMean

/-! Actual second moments of the bounded small-band compound process.
These are derived from the Poisson clock and iid marks, not imposed as
conditional moment or small-jump process contracts. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_second_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    (∫ ω : StableLevyCompoundPathSample, (stableLevyCompoundPath ω t)^2 ∂stableLevyCompoundPathInput μ rate) =
      rate*(t : ℝ)*Var[id;μ] + ((rate*(t : ℝ))^2+rate*(t : ℝ))*(∫ x : ℝ,x ∂μ)^2 := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let N : StableLevyCompoundPathSample → ℕ := fun ω => sourcePoissonCount ω.1.val t
  let G : ℕ → (ℕ → ℝ) → ℝ := fun n z => (∑ i ∈ Finset.range n,z i)^2
  let K : ℕ → ℝ := fun n => ((b : ℝ)*(n : ℝ))^2
  have hN : Measurable N := (measurable_sourcePoissonCount _).comp (measurable_subtype_coe.comp measurable_fst)
  have hG (n : ℕ) : Measurable (G n) := (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).pow_const 2
  have hK (n : ℕ) : ∀ᵐ ω ∂Q, ‖G n ω.2‖ ≤ K n := by
    filter_upwards [stableLevyCompoundPath_partial_sum_bound_ae μ rate hr b hb] with ω hω
    have hh := hω n
    change |(∑ i ∈ Finset.range n,ω.2 i)^2| ≤ ((b : ℝ)*(n : ℝ))^2
    rw [abs_of_nonneg (sq_nonneg _)]
    change |∑ i ∈ Finset.range n,ω.2 i| ≤ (b : ℝ)*(n : ℝ) at hh
    have h1 := (abs_le.mp hh).1
    have h2 := (abs_le.mp hh).2
    have hprod := mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (b : ℝ)*(n : ℝ)+(∑ i ∈ Finset.range n,ω.2 i) by linarith)
    nlinarith
  have hn2 : MemLp (fun ω => (b : ℝ)*(N ω : ℝ)) 2 Q :=
    (stableLevyCompoundPath_count_memLp_two μ rate hr t).const_mul (b : ℝ)
  have hKC : Integrable (fun ω => K (N ω)) Q :=
    (memLp_two_iff_integrable_sq hn2.aestronglyMeasurable).mp hn2
  have hNX : IndepFun N Prod.snd Q := indepFun_prod
    ((measurable_sourcePoissonCount _).comp measurable_subtype_coe) measurable_id
  have hh := stableLevy_countable_selection_condExp_integrable_bound Q N hN Prod.snd measurable_snd hNX G hG K hK hKC
  have hM : Q.map Prod.snd = stableLevyOriginalIidLaw μ :=
    (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ)).map_eq
  rw [hM] at hh
  have hμ2 := stableLevy_bounded_mark_memLp_two μ b hb
  have hfixed (n : ℕ) : (∫ z,G n z ∂stableLevyOriginalIidLaw μ) =
      (n : ℝ)*Var[id;μ]+(n : ℝ)^2*(∫ x : ℝ,x ∂μ)^2 := by
    simpa only [G,stableLevyOriginalCoordinate] using stableLevy_iid_sum_second (stableLevyOriginalIidLaw μ)
      stableLevyOriginalCoordinate μ (stableLevyOriginalCoordinate_hasLaw μ) (stableLevyOriginalCoordinate_independent μ) hμ2 n
  have hCE := hh.trans (Eventually.of_forall (fun ω => hfixed (N ω)))
  have hInt := integral_congr_ae hCE
  rw [integral_condExp hN.comap_le] at hInt
  change (∫ ω,(stableLevyCompoundPath ω t)^2 ∂Q) =
    ∫ ω,(N ω : ℝ)*Var[id;μ]+(N ω : ℝ)^2*(∫ x : ℝ,x ∂μ)^2 ∂Q at hInt
  have hn := stableLevyCompoundPath_count_memLp_two μ rate hr t
  have hni := hn.integrable (by norm_num)
  have hns := (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).mp hn
  rw [integral_add (hni.mul_const _) (hns.mul_const _),integral_mul_const,integral_mul_const,
    stableLevyCompoundPath_count_mean μ rate hr t,stableLevyCompoundPath_count_second μ rate hr t] at hInt
  exact hInt


theorem stableLevyCompoundPath_variance_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    Var[(fun ω : StableLevyCompoundPathSample => stableLevyCompoundPath ω t);stableLevyCompoundPathInput μ rate] =
      rate*(t : ℝ)*(∫ x : ℝ,x^2 ∂μ) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  have hv := variance_eq_sub (stableLevyCompoundPath_memLp_two_bounded_marks μ rate hr b hb t)
  simp only [Pi.pow_apply] at hv
  rw [stableLevyCompoundPath_second_bounded_marks μ rate hr b hb t,
    stableLevyCompoundPath_mean_bounded_marks μ rate hr b hb t] at hv
  have hm := variance_eq_sub (stableLevy_bounded_mark_memLp_two μ b hb)
  simp only [Pi.pow_apply,id_eq] at hm
  rw [hm] at hv
  rw [hv]
  ring

theorem stableLevyCompoundPath_centered_second_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    (∫ ω : StableLevyCompoundPathSample,
      (stableLevyCompoundPath ω t-rate*(t : ℝ)*(∫ x : ℝ,x ∂μ))^2 ∂stableLevyCompoundPathInput μ rate) =
      rate*(t : ℝ)*(∫ x : ℝ,x^2 ∂μ) := by
  have hv := variance_eq_integral (μ := stableLevyCompoundPathInput μ rate) (stableLevyCompoundPath_measurable t).aemeasurable
  rw [stableLevyCompoundPath_mean_bounded_marks μ rate hr b hb t,
    stableLevyCompoundPath_variance_bounded_marks μ rate hr b hb t] at hv
  exact hv.symm

end ProSto.Basics
