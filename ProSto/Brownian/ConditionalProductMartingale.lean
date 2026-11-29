import ProSto.Brownian.ConditionalProductMartingaleStep
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Martingale.Basic

/-!
# Martingale assembly for the compensated Brownian coordinate product

Source: `ch-brownien.tex`, theorem `bmdm`, item (ii), lines 458–466. For each
`s≤t`, the source conditions the increment product to
`(t-s)δ`, the coordinate endpoints to their values at `s`, and expands the
endpoint product. Applying `conditional_centered_endpoint_product` gives the
martingale conditional-expectation identity. This module assembles those
identities into a martingale; it keeps them as explicit hypotheses and does
not derive them from a Brownian-motion structure, independent increments, or
coordinate covariance. Strong adaptedness and integrability of the product
are also explicit inputs, corresponding to the source's opening sentence
“Les mesurabilités et intégrabilités sont claires.”
-/

open MeasureTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Given the conditional mean and increment-product identities used in the
course's proof, the compensated product of two coordinates is a martingale.
`δ` is the fixed value `1_{j=k}`. The moment and measurability hypotheses are
stated explicitly; in a Brownian application they must be proved from the
Brownian assumptions and the condition `B₀ ∈ L²`. -/
theorem compensated_coordinate_product_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ)
    (Bj Bk : ℝ≥0 → Ω → ℝ) (δ : ℝ)
    (hBj_adapted : StronglyAdapted ℱ Bj)
    (hBk_adapted : StronglyAdapted ℱ Bk)
    (hBj_integrable : ∀ t, Integrable (Bj t) μ)
    (hBk_integrable : ∀ t, Integrable (Bk t) μ)
    (hIncrement_integrable : ∀ s t, Integrable
      (fun ω => (Bj t ω - Bj s ω) * (Bk t ω - Bk s ω)) μ)
    (hCross1_integrable : ∀ s t, Integrable
      (fun ω => Bj t ω * Bk s ω) μ)
    (hCross2_integrable : ∀ s t, Integrable
      (fun ω => Bj s ω * Bk t ω) μ)
    (hBase_integrable : ∀ s, Integrable
      (fun ω => Bj s ω * Bk s ω) μ)
    (hCorrection_integrable : ∀ t, Integrable (fun _ : Ω => (t : ℝ) * δ) μ)
    (hMeanJ : ∀ s t, s ≤ t → μ[Bj t | ℱ s] =ᵐ[μ] Bj s)
    (hMeanK : ∀ s t, s ≤ t → μ[Bk t | ℱ s] =ᵐ[μ] Bk s)
    (hIncrement_conditional : ∀ s t, s ≤ t →
      μ[(fun ω => (Bj t ω - Bj s ω) * (Bk t ω - Bk s ω)) | ℱ s]
        =ᵐ[μ] fun _ => ((t : ℝ) - (s : ℝ)) * δ) :
    Martingale (fun t ω => Bj t ω * Bk t ω - (t : ℝ) * δ) ℱ μ ∧
      ∀ t, Integrable
        (fun ω => Bj t ω * Bk t ω - (t : ℝ) * δ) μ := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => Bj t ω * Bk t ω - (t : ℝ) * δ
  have hX_adapted : StronglyAdapted ℱ X := by
    intro t
    change StronglyMeasurable[ℱ t]
      (fun ω => Bj t ω * Bk t ω - (t : ℝ) * δ)
    exact (hBj_adapted t).mul (hBk_adapted t) |>.sub stronglyMeasurable_const
  refine ⟨?_, ?_⟩
  · refine ⟨hX_adapted, ?_⟩
    intro s t hst
    have hstep := conditional_centered_endpoint_product μ (ℱ s)
      (ℱ.le s) (Bj t) (Bk t) (Bj s) (Bk s)
      (s : ℝ) (t : ℝ) δ
      (hBj_adapted s) (hBk_adapted s)
      (hBj_integrable t) (hBk_integrable t)
      (hIncrement_integrable s t) (hCross1_integrable s t)
      (hCross2_integrable s t) (hBase_integrable s)
      (hCorrection_integrable t)
      (hMeanJ s t hst) (hMeanK s t hst) (hIncrement_conditional s t hst)
    simpa [X] using hstep
  · intro t
    have hproduct : Integrable (fun ω => Bj t ω * Bk t ω) μ := by
      simpa using hCross1_integrable t t
    have hcorrection := hCorrection_integrable t
    change Integrable
      ((fun ω => Bj t ω * Bk t ω) - (fun _ => (t : ℝ) * δ)) μ
    exact hproduct.sub hcorrection

end ProSto.Brownian
