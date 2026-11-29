import ProSto.Basics.StableUniversalityLacunarySecondMoment
import ProSto.Basics.StableLevyOriginalIidModel

/-! A genuine original-space iid model of the explicit centered integrable
infinite-second-moment law. No stable-domain exclusion is claimed yet. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

def stableUniversalityIidProbability : Measure StableLevyCanonicalSample :=
  stableLevyOriginalIidLaw stableUniversalityLacunaryLaw

instance stableUniversalityIidProbability_probability : IsProbabilityMeasure stableUniversalityIidProbability :=
  stableLevyOriginalIidLaw_probability _

lemma stableUniversalityIid_hasLaw (k : ℕ) :
    HasLaw (stableLevyOriginalCoordinate k) stableUniversalityLacunaryLaw stableUniversalityIidProbability :=
  stableLevyOriginalCoordinate_hasLaw _ k

lemma stableUniversalityIid_independent : iIndepFun stableLevyOriginalCoordinate stableUniversalityIidProbability :=
  stableLevyOriginalCoordinate_independent _

lemma stableUniversalityIid_integrable (k : ℕ) :
    Integrable (stableLevyOriginalCoordinate k) stableUniversalityIidProbability :=
  (stableUniversalityIid_hasLaw k).integrable stableUniversalityLacunaryLaw_integrable_id

lemma stableUniversalityIid_centered (k : ℕ) :
    (∫ ω, stableLevyOriginalCoordinate k ω ∂stableUniversalityIidProbability)=0 :=
  (stableUniversalityIid_hasLaw k).integral_eq.trans stableUniversalityLacunaryLaw_centered

lemma stableUniversalityIid_second_moment_infinite (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((stableLevyOriginalCoordinate k ω)^2) ∂stableUniversalityIidProbability)=⊤ :=
  ((stableUniversalityIid_hasLaw k).lintegral_comp (by fun_prop)).trans
    stableUniversalityLacunaryLaw_second_moment_infinite

end ProSto.Basics
