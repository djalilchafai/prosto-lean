import ProSto.Brownian.EnglishBrownianMarkovDefinitions
import ProSto.Brownian.EnglishBrownianMarkovCounterexample
import Mathlib.MeasureTheory.Integral.Prod

/-! The specified Brownian transition implies general Markov. The genuine
non-Markov countermodel therefore also refutes that stronger reading; a
failure of the stronger reading alone would not prove the converse failure. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem SourceNaturalBrownianTransition.implies_general_markov
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} {hm : ∀t, Measurable (B t)}
    (h : SourceNaturalBrownianTransition P B hm) : SourceNaturalBoundedTestMarkov P B hm := by
  intro s t hst f hf C hb
  have hT := h s t hst f hf C hb
  let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
  let K : Ω → ℝ := fun ω => ∫ z, f (B s ω+z) ∂sourceBrownianGaussian d (t-s)
  have : IsProbabilityMeasure (sourceBrownianGaussian d (t-s)) := by
    unfold sourceBrownianGaussian
    infer_instance
  have hKS : StronglyMeasurable[sourceMarkovCurrentSigma B s] K := by
    have hI : StronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f (p.1+p.2)) :=
      (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    have hI' : Measurable (fun x : Fin d → ℝ =>
        ∫ z, f (x+z) ∂sourceBrownianGaussian d (t-s)) := hI.integral_prod_right'.measurable
    exact (hI'.comp (comap_measurable (B s))).stronglyMeasurable
  have hKI : Integrable K P := integrable_condExp.congr hT
  have hKCE : P[K | sourceMarkovCurrentSigma B s]=K :=
    condExp_of_stronglyMeasurable (hm s).comap_le hKS hKI
  have ha := (Filtration.stronglyAdapted_natural (fun r => (hm r).stronglyMeasurable) s).measurable
  have hTower := condExp_condExp_of_le (μ := P) (f := fun ω => f (B t ω)) ha.comap_le (F.le s)
  have hChange := condExp_congr_ae (m := sourceMarkovCurrentSigma B s) hT
  change P[P[(fun ω => f (B t ω)) | F s] | sourceMarkovCurrentSigma B s] =ᵐ[P]
    P[K | sourceMarkovCurrentSigma B s] at hChange
  rw [hKCE] at hChange
  exact hT.trans (hTower.symm.trans hChange).symm

theorem englishBrownianNonMarkov_not_Brownian_transition :
    ¬ SourceNaturalBrownianTransition (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable :=
  fun h => englishBrownianNonMarkov_not_natural_markov h.implies_general_markov

end ProSto.Brownian
