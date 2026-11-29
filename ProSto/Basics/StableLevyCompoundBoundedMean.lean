import ProSto.Basics.StableLevyCompoundBoundedMarks
import ProSto.Basics.StableLevyIidFiniteSumMoments
import ProSto.Basics.StableLevyIntegrableCountableSelection

/-! The actual mean of a bounded-mark compound process is derived by
conditioning on its actual clock count. Only the small-band mark bound
is used; the original heavy-tailed law is not given an extra moment. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_mean_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    (∫ ω : StableLevyCompoundPathSample, stableLevyCompoundPath ω t ∂stableLevyCompoundPathInput μ rate) =
      rate*(t : ℝ)*(∫ x : ℝ, x ∂μ) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let N : StableLevyCompoundPathSample → ℕ := fun ω => sourcePoissonCount ω.1.val t
  let G : ℕ → (ℕ → ℝ) → ℝ := fun n z => ∑ i ∈ Finset.range n,z i
  let K : ℕ → ℝ := fun n => (b : ℝ)*(n : ℝ)
  have hN : Measurable N := (measurable_sourcePoissonCount _).comp (measurable_subtype_coe.comp measurable_fst)
  have hG (n : ℕ) : Measurable (G n) := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hK (n : ℕ) : ∀ᵐ ω ∂Q, ‖G n ω.2‖ ≤ K n :=
    (stableLevyCompoundPath_partial_sum_bound_ae μ rate hr b hb).mono (fun ω hω => hω n)
  have hKC : Integrable (fun ω => K (N ω)) Q :=
    ((stableLevyCompoundPath_count_memLp_two μ rate hr t).integrable (by norm_num)).const_mul (b : ℝ)
  have hNX : IndepFun N Prod.snd Q := indepFun_prod
    ((measurable_sourcePoissonCount _).comp measurable_subtype_coe) measurable_id
  have hh := stableLevy_countable_selection_condExp_integrable_bound Q N hN Prod.snd measurable_snd hNX G hG K hK hKC
  have hM : Q.map Prod.snd = stableLevyOriginalIidLaw μ :=
    (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ)).map_eq
  rw [hM] at hh
  have hμ1 : Integrable (id : ℝ → ℝ) μ := (stableLevy_bounded_mark_memLp_two μ b hb).integrable (by norm_num)
  have hfixed (n : ℕ) : (∫ z, G n z ∂stableLevyOriginalIidLaw μ) = (n : ℝ)*(∫ x : ℝ,x ∂μ) := by
    simpa only [G,stableLevyOriginalCoordinate] using stableLevy_iid_sum_mean (stableLevyOriginalIidLaw μ)
      stableLevyOriginalCoordinate μ (stableLevyOriginalCoordinate_hasLaw μ) hμ1 n
  have hCE := hh.trans (Eventually.of_forall (fun ω => hfixed (N ω)))
  have hInt := integral_congr_ae hCE
  rw [integral_condExp hN.comap_le] at hInt
  change (∫ ω, stableLevyCompoundPath ω t ∂Q) = ∫ ω,(N ω : ℝ)*(∫ x : ℝ,x ∂μ) ∂Q at hInt
  have hmean : (∫ ω,(N ω : ℝ) ∂Q) = rate*(t : ℝ) := stableLevyCompoundPath_count_mean μ rate hr t
  rw [integral_mul_const,hmean] at hInt
  exact hInt

end ProSto.Basics
