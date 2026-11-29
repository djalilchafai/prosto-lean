import ProSto.Brownian.WienerSourceCanonicalBrownian
import ProSto.Brownian.BmdmSourceIncrementMoments
import Mathlib.Probability.BrownianMotion.Basic

/-! The actual canonical Wiener coordinate, as a scalar Brownian motion.
This bridge changes no probability space or path law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def wienerRecapCanonicalScalar (t : ℝ≥0) (w : SourceWienerPath 1) : ℝ := w t 0

lemma wienerRecapCanonicalScalar_isBrownian :
    IsBrownianReal wienerRecapCanonicalScalar (sourceWienerMeasure 1) := by
  have hb := sourceWiener_canonical_Brownian 1
  have hs : IsSourceFilteredBrownianFromStart 1 (sourceWienerMeasure 1)
      (sourceWienerFiltration 1) (sourceWienerEvaluation 1) :=
    ⟨hb.adapted, hb.continuous_ae, hb.increment_law, hb.increment_indep⟩
  have hl (t : ℝ≥0) : HasLaw (wienerRecapCanonicalScalar t) (gaussianReal 0 t) (sourceWienerMeasure 1) := by
    have h := hs.coordinate_increment_law 0 t bot_le 0
    simp only [tsub_zero] at h
    apply h.congr
    filter_upwards [hb.zero_ae] with ω hω
    change ω t 0=ω t 0-ω 0 0
    have hz := congrFun hω 0
    simpa only [sourceWienerEvaluation, Pi.zero_apply] using (sub_eq_self.mpr hz).symm
  have hi : HasIndepIncrements wienerRecapCanonicalScalar (sourceWienerMeasure 1) := by
    intro n u hu
    exact (sourceWiener_hasIndepIncrements 1 n u hu).comp
      (fun _ v => v 0) (fun _ => measurable_pi_apply 0)
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw hl hi, ?_⟩
  exact Eventually.of_forall (fun w => (continuous_apply 0).comp w.continuous)

end ProSto.Brownian
