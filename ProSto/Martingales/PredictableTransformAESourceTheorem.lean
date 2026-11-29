import ProSto.Martingales.PredictableTransformAESourceClipping

/-! All four original `marpon` clauses, with boundedness and positivity in
the explicitly AE sense defined at ch-martingales.tex61–65. The conclusion
is the transform of the original raw predictable H, not the clipped one. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (H X : ℕ → Ω → ℝ)

theorem predictableTransformAE_source_stronglyAdapted (hH : IsStronglyPredictable ℱ H)
    (hX : StronglyAdapted ℱ X) : StronglyAdapted ℱ (discreteTransform H X) := by
  intro n
  exact (discreteTransform_adapted ℱ H X (fun k => (hH.stronglyAdapted k).measurable)
    (fun k => (hX k).measurable) n).stronglyMeasurable

theorem predictableTransformAE_source_martingale (hH : IsStronglyPredictable ℱ H)
    (hB : ∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C) (hX : Martingale X ℱ μ) :
    Martingale (discreteTransform H X) ℱ μ := by
  obtain ⟨C,hC,hB⟩ := hB
  have hm := predictable_bounded_transform_is_martingale μ ℱ (predictableTransformAEClip C H) X
    (predictableTransformAEClip_predictable ℱ H C hH)
    ⟨C,hC.le,predictableTransformAEClip_bound H C hC.le⟩ hX
  exact hm.congr (predictableTransformAE_source_stronglyAdapted ℱ H X hH hX.stronglyAdapted)
    (discreteTransform_ae_congr_integrand μ H _ X (predictableTransformAEClip_ae μ H C hB))

theorem predictableTransformAE_source_submartingale (hH : IsStronglyPredictable ℱ H)
    (hB : ∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C)
    (hp : ∀ n,0≤ᵐ[μ] H n) (hX : Submartingale X ℱ μ) :
    Submartingale (discreteTransform H X) ℱ μ := by
  obtain ⟨C,hC,hB⟩ := hB
  have hm := predictable_bounded_positive_transform_is_submartingale μ ℱ (predictableTransformAEPositiveClip C H) X
    (predictableTransformAEPositiveClip_predictable ℱ H C hH)
    ⟨C,hC.le,fun n ω => (predictableTransformAEPositiveClip_bound H C hC.le n ω).2⟩
    (fun n ω => (predictableTransformAEPositiveClip_bound H C hC.le n ω).1) hX
  exact hm.congr (predictableTransformAE_source_stronglyAdapted ℱ H X hH hX.stronglyAdapted)
    (discreteTransform_ae_congr_integrand μ H _ X (predictableTransformAEPositiveClip_ae μ H C hB hp))

theorem predictableTransformAE_source_supermartingale (hH : IsStronglyPredictable ℱ H)
    (hB : ∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C)
    (hp : ∀ n,0≤ᵐ[μ] H n) (hX : Supermartingale X ℱ μ) :
    Supermartingale (discreteTransform H X) ℱ μ := by
  obtain ⟨C,hC,hB⟩ := hB
  have hm := discreteTransform_supermartingale μ ℱ (predictableTransformAEPositiveClip C H) X hX
    (fun n => (predictableTransformAEPositiveClip_predictable ℱ H C hH |>.measurable_add_one n).measurable)
    (fun n ω => (predictableTransformAEPositiveClip_bound H C hC.le (n+1) ω).1) C
    (fun n ω => (predictableTransformAEPositiveClip_bound H C hC.le (n+1) ω).2)
  exact hm.congr (predictableTransformAE_source_stronglyAdapted ℱ H X hH hX.stronglyAdapted)
    (discreteTransform_ae_congr_integrand μ H _ X (predictableTransformAEPositiveClip_ae μ H C hB hp))

theorem marpon_ae_full_source_lemma :
    (Adapted ℱ H → Adapted ℱ X → Adapted ℱ (discreteTransform H X)) ∧
    (IsStronglyPredictable ℱ H → (∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C) →
      Martingale X ℱ μ → Martingale (discreteTransform H X) ℱ μ) ∧
    (IsStronglyPredictable ℱ H → (∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C) →
      (∀ n,0≤ᵐ[μ] H n) → Supermartingale X ℱ μ → Supermartingale (discreteTransform H X) ℱ μ) ∧
    (IsStronglyPredictable ℱ H → (∃ C : ℝ,0<C ∧ ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C) →
      (∀ n,0≤ᵐ[μ] H n) → Submartingale X ℱ μ → Submartingale (discreteTransform H X) ℱ μ) :=
  ⟨discreteTransform_adapted ℱ H X,predictableTransformAE_source_martingale μ ℱ H X,
    predictableTransformAE_source_supermartingale μ ℱ H X,predictableTransformAE_source_submartingale μ ℱ H X⟩

end ProSto.Martingales
