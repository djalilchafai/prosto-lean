import ProSto.Basics.StableLevyOriginalIidModel
import ProSto.Poisson.InsuranceCompoundPoissonCharacteristic

/-! Actual canonical compound-Poisson laws for arbitrary jump laws. The
random count and the iid samples live on an explicit product probability
space; their characteristic function is derived from independence. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyCompoundPoissonInput (μ : Measure ℝ) (r : ℝ≥0) :
    Measure (ℕ × StableLevyCanonicalSample) :=
  (poissonMeasure r).prod (stableLevyOriginalIidLaw μ)

instance stableLevyCompoundPoissonInput_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) : IsProbabilityMeasure (stableLevyCompoundPoissonInput μ r) := by
  unfold stableLevyCompoundPoissonInput
  infer_instance

def stableLevyCompoundPoissonLaw (μ : Measure ℝ) (r : ℝ≥0) : Measure ℝ :=
  (stableLevyCompoundPoissonInput μ r).map ProSto.Poisson.insuranceCompoundRandomSum

instance stableLevyCompoundPoissonLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) : IsProbabilityMeasure (stableLevyCompoundPoissonLaw μ r) := by
  unfold stableLevyCompoundPoissonLaw
  infer_instance

theorem stableLevyCompoundPoissonLaw_characteristic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (t : ℝ) :
    charFun (stableLevyCompoundPoissonLaw μ r) t =
      Complex.exp ((r : ℂ)*(charFun μ t-1)) := by
  let Q := stableLevyCompoundPoissonInput μ r
  let X : ℕ → (ℕ × StableLevyCanonicalSample) → ℝ := fun i ω => ω.2 i
  have hX (i : ℕ) : Measurable (X i) := (measurable_pi_apply i).comp measurable_snd
  have hl (i : ℕ) : HasLaw (X i) μ Q :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).comp
      (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ))).hasLaw
  have hi : iIndepFun X Q := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀
      (measurable_pi_iff.mpr hX).aemeasurable).mpr
    have he : (fun ω i => X i ω) = Prod.snd := rfl
    rw [he]
    have hs : Q.map Prod.snd = stableLevyOriginalIidLaw μ :=
      (measurePreserving_snd : MeasurePreserving Prod.snd Q
        (stableLevyOriginalIidLaw μ)).map_eq
    rw [hs]
    change stableLevyOriginalIidLaw μ = Measure.infinitePi (fun i => Q.map (X i))
    simp_rw [(hl _).map_eq]
    rfl
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) Q Q :=
    ⟨(hl i).aemeasurable,(hl 0).aemeasurable,(hl i).map_eq.trans (hl 0).map_eq.symm⟩
  have hN : HasLaw Prod.fst (poissonMeasure r) Q :=
    (measurePreserving_fst : MeasurePreserving Prod.fst Q (poissonMeasure r)).hasLaw
  have hind : IndepFun Prod.fst (fun ω i => X i ω) Q :=
    indepFun_prod measurable_id measurable_id
  have hh := ProSto.Poisson.insuranceCompoundPoisson_charFun Q Prod.fst measurable_fst r hN
    X hX hi hid hind t
  rw [(hl 0).map_eq] at hh
  exact hh

end ProSto.Basics
