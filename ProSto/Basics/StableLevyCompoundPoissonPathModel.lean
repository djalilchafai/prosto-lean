import ProSto.Basics.StableLevyCompoundPoissonLaw
import ProSto.Poisson.SourcePoissonGoodClockModel
import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.InsuranceFortuneCadlag

/-! Actual finite-intensity compound-Poisson paths with arbitrary jump
law on an explicit clock × iid-mark space. No jump moments are required.
This is a construction prerequisite for the small-jump path limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

abbrev StableLevyCompoundPathSample := SourcePoissonGoodClock × StableLevyCanonicalSample

def stableLevyCompoundPathInput (μ : Measure ℝ) (rate : ℝ) : Measure StableLevyCompoundPathSample :=
  (sourcePoissonGoodClockLaw rate).prod (stableLevyOriginalIidLaw μ)

theorem stableLevyCompoundPathInput_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) : IsProbabilityMeasure (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  unfold stableLevyCompoundPathInput
  infer_instance

def stableLevyCompoundPath (ω : StableLevyCompoundPathSample) (t : ℝ≥0) : ℝ :=
  ∑ j ∈ Finset.range (sourcePoissonCount ω.1.val t), ω.2 j

theorem stableLevyCompoundPath_measurable (t : ℝ≥0) :
    Measurable (fun ω : StableLevyCompoundPathSample => stableLevyCompoundPath ω t) := by
  exact insuranceCompoundRandomSum_measurable.comp
    (((measurable_sourcePoissonCount t).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)

theorem stableLevyCompoundPath_isCadlag (ω : StableLevyCompoundPathSample) :
    IsCadlag (stableLevyCompoundPath ω) := by
  have hh := insuranceFortune_isCadlag ω.1.val (fun j => -ω.2 j) 0 0 ω.1.property.1 ω.1.property.2
  have he : insuranceRuinFortune ω.1.val (fun j => -ω.2 j) 0 0 = stableLevyCompoundPath ω := by
    funext t
    simp [insuranceRuinFortune,stableLevyCompoundPath]
  rw [he] at hh
  exact hh

theorem stableLevyCompoundPath_count_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) :
    HasLaw (fun ω : StableLevyCompoundPathSample => sourcePoissonCount ω.1.val t)
      (poissonMeasure ⟨rate*(t : ℝ),mul_nonneg hr.le t.prop⟩)
      (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  have hc := sourcePoisson_count_has_poisson_law (sourcePoissonGoodClockLaw rate)
    (fun j w => w.val j) (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
    rate hr (sourcePoissonGoodClockLaw_coordinate_law rate hr)
    (sourcePoissonGoodClockLaw_independent rate hr) t t.prop
  exact hc.fun_comp (measurePreserving_fst : MeasurePreserving Prod.fst
    (stableLevyCompoundPathInput μ rate) (sourcePoissonGoodClockLaw rate)).hasLaw

theorem stableLevyCompoundPath_characteristic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) (θ : ℝ) :
    charFun ((stableLevyCompoundPathInput μ rate).map (fun ω => stableLevyCompoundPath ω t)) θ =
      Complex.exp ((((rate*(t : ℝ) : ℝ) : ℂ))*(charFun μ θ-1)) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let X : ℕ → StableLevyCompoundPathSample → ℝ := fun j ω => ω.2 j
  have hm (j : ℕ) : Measurable (X j) := (measurable_pi_apply j).comp measurable_snd
  have hl (j : ℕ) : HasLaw (X j) μ Q :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).comp
      (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ))).hasLaw
  have hi : iIndepFun X Q := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀ (measurable_pi_iff.mpr hm).aemeasurable).mpr
    change Q.map Prod.snd = Measure.infinitePi (fun j => Q.map (X j))
    have hs : Q.map Prod.snd = stableLevyOriginalIidLaw μ :=
      (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ)).map_eq
    rw [hs]
    simp_rw [(hl _).map_eq]
    rfl
  have hid (j : ℕ) : IdentDistrib (X j) (X 0) Q Q :=
    ⟨(hl j).aemeasurable,(hl 0).aemeasurable,(hl j).map_eq.trans (hl 0).map_eq.symm⟩
  let N : StableLevyCompoundPathSample → ℕ := fun ω => sourcePoissonCount ω.1.val t
  have hN : Measurable N := (measurable_sourcePoissonCount t).comp
    (measurable_subtype_coe.comp measurable_fst)
  have hNX : IndepFun N (fun ω j => X j ω) Q :=
    indepFun_prod ((measurable_sourcePoissonCount t).comp measurable_subtype_coe) measurable_id
  have hh := insuranceCompoundPoisson_charFun Q N hN
    ⟨rate*(t : ℝ),mul_nonneg hr.le t.prop⟩ (stableLevyCompoundPath_count_law μ rate hr t)
    X hm hi hid hNX θ
  rw [(hl 0).map_eq] at hh
  exact hh

end ProSto.Basics
