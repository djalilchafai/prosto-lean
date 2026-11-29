import ProSto.Conditioning.SourceConvexArchiveExtendedJensen
import ProSto.Conditioning.SourceConditionalIndependentMean

/-! Actual unconditional extended Jensen, derived by integrating the
conditional bound on the trivial sigma algebra. No convex-input moment is
assumed, including when its positive expectation is infinite. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_unconditional_jensen
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ univ ψ) :
    ENNReal.ofReal (ψ (∫ ω,X ω ∂P)) ≤ ∫⁻ ω, ENNReal.ofReal (ψ (X ω)) ∂P := by
  have hc : Continuous ψ := continuousOn_univ.mp (hψ.continuousOn isOpen_univ)
  have hv : AEMeasurable (fun ω => ENNReal.ofReal (ψ (X ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hc.measurable.comp_aemeasurable hi.aemeasurable)
  have hx := sourceSignedCandidate_trivial_mean P X hi
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (ψ (sourceSignedConditionalCandidate P ⊥ bot_le X hi ω)) ∂P := by
      rw [lintegral_congr_ae (hx.mono fun _ h => congrArg (fun z => ENNReal.ofReal (ψ z)) h)]
      simp
    _ ≤ ∫⁻ ω, sourcePositiveConditionalAECandidate P ⊥ bot_le
        (fun ω => ENNReal.ofReal (ψ (X ω))) hv ω ∂P :=
      lintegral_mono_ae (sourceConvexExtended_jensen P ⊥ bot_le X hi ψ hψ)
    _ = _ := sourceConvexExtended_positive_lintegral P ⊥ bot_le _ hv

end ProSto.Conditioning
