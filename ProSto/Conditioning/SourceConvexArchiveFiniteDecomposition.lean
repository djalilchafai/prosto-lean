import ProSto.Conditioning.SourceConvexArchiveFiniteMoment
import ProSto.Conditioning.SourceConditionalIndependentMean

/-! Finite-moment Jensen-gap interpretation of conditioning663–664.
This is an explicitly labelled companion, not a claim that arbitrary convex
loss is minimized at the mean or that the extended-moment archive is closed. -/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

def sourceConvexArchiveDispersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ ω, φ (X ω) ∂P)-φ (∫ ω, X ω ∂P)

def sourceConvexArchiveConditionalGap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (φ : ℝ → ℝ) (hX : Integrable X P)
    (hφX : Integrable (fun ω => φ (X ω)) P) : Ω → ℝ :=
  fun ω => sourceSignedConditionalCandidate P B hB (fun ω => φ (X ω)) hφX ω-
    φ (sourceSignedConditionalCandidate P B hB X hX ω)

theorem sourceConvexArchive_conditional_gap_properties
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ univ φ) (hX : Integrable X P)
    (hφX : Integrable (fun ω => φ (X ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    Measurable[B] (sourceConvexArchiveConditionalGap P B hB X φ hX hφX) ∧
      Integrable (sourceConvexArchiveConditionalGap P B hB X φ hX hφX) P ∧
      0 ≤ᵐ[P] sourceConvexArchiveConditionalGap P B hB X φ hX hφX := by
  letI : MeasurableSpace Ω := mΩ
  have hc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hm := (sourceSignedCandidate_properties P B hB X hX).1
  have ht := sourceSignedCandidate_properties P B hB (fun ω => φ (X ω)) hφX
  refine ⟨ht.1.sub (hc.measurable.comp hm),ht.2.1.sub
    (sourceConvexArchive_conditional_moment_integrable P B hB X φ hφ hX hφX),?_⟩
  filter_upwards [sourceSignedCandidate_jensen P B hB X φ hφ hX hφX] with ω hω
  exact sub_nonneg.mpr hω

theorem sourceConvexArchive_dispersion_nonnegative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (hX : Integrable X P) (hφX : Integrable (fun ω => φ (X ω)) P) :
    0 ≤ sourceConvexArchiveDispersion P X φ := by
  have hbound : ∀ᵐ ω ∂P, φ (∫ ω, X ω ∂P) ≤ ∫ ω, φ (X ω) ∂P := by
    filter_upwards [sourceSignedCandidate_jensen P ⊥ bot_le X φ hφ hX hφX,
      sourceSignedCandidate_trivial_mean P X hX,
      sourceSignedCandidate_trivial_mean P (fun ω => φ (X ω)) hφX] with ω hj hx hφx
    simpa only [hx,hφx] using hj
  obtain ⟨ω,hω⟩ := hbound.exists
  exact sub_nonneg.mpr hω

theorem sourceConvexArchive_total_dispersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ univ φ) (hX : Integrable X P)
    (hφX : Integrable (fun ω => φ (X ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveDispersion P X φ =
      (∫ ω, sourceConvexArchiveConditionalGap P B hB X φ hX hφX ω ∂P)+
        sourceConvexArchiveDispersion P (sourceSignedConditionalCandidate P B hB X hX) φ := by
  letI : MeasurableSpace Ω := mΩ
  have hi := sourceConvexArchive_conditional_moment_integrable P B hB X φ hφ hX hφX
  unfold sourceConvexArchiveDispersion sourceConvexArchiveConditionalGap
  rw [integral_sub (sourceSignedCandidate_properties P B hB _ hφX).2.1 hi,
    sourceSignedCandidate_integral P B hB _ hφX,
    sourceSignedCandidate_integral P B hB X hX]
  ring

end ProSto.Conditioning
