import ProSto.Basics.StableDomainOfAttractionOriginalSums
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib

/-! Canonical actual iid samples for every primitive original law, and
in particular all asymmetric Pareto tail-domain models. These establish
satisfiability of inputs, not a limit theorem. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Basics

abbrev StableLevyCanonicalSample := ℕ → ℝ

def stableLevyOriginalIidLaw (μ : Measure ℝ) : Measure StableLevyCanonicalSample :=
  Measure.infinitePi (fun _ : ℕ => μ)

instance stableLevyOriginalIidLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (stableLevyOriginalIidLaw μ) := by
  unfold stableLevyOriginalIidLaw
  infer_instance

def stableLevyOriginalCoordinate (n : ℕ) (ω : StableLevyCanonicalSample) : ℝ := ω n

theorem stableLevyOriginalCoordinate_measurable (n : ℕ) :
    Measurable (stableLevyOriginalCoordinate n) := measurable_pi_apply n

theorem stableLevyOriginalCoordinate_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    HasLaw (stableLevyOriginalCoordinate n) μ (stableLevyOriginalIidLaw μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).hasLaw

theorem stableLevyOriginalCoordinate_independent (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun stableLevyOriginalCoordinate (stableLevyOriginalIidLaw μ) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

theorem stableLevyOriginalCoordinate_identDistrib (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IdentDistrib (stableLevyOriginalCoordinate n) (stableLevyOriginalCoordinate 0)
      (stableLevyOriginalIidLaw μ) (stableLevyOriginalIidLaw μ) :=
  ⟨(stableLevyOriginalCoordinate_hasLaw μ n).aemeasurable,
    (stableLevyOriginalCoordinate_hasLaw μ 0).aemeasurable,
    (stableLevyOriginalCoordinate_hasLaw μ n).map_eq.trans
      (stableLevyOriginalCoordinate_hasLaw μ 0).map_eq.symm⟩

end ProSto.Basics
