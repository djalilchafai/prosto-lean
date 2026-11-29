import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-827-137`, lines 827–831.

This file gives the shared dominated-reference construction. A measurable
nonnegative density on a product reference measure has a marginal density
obtained by integrating one coordinate, and its normalized positive finite
fibers are probability measures. The reference measures are arbitrary
sigma-finite measures, so counting and Lebesgue measure are instances of the
same statements. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The marginal density in the second coordinate of a product-space density
with respect to arbitrary reference measures. -/
noncomputable def sourceDominatedReferenceSecondMarginal
    (μ : Measure α) (f : α × β → ℝ≥0∞) (y : β) : ℝ≥0∞ :=
  ∫⁻ x, f (x, y) ∂μ

/-- The row conditional measure obtained by dividing a joint density by its
second-coordinate marginal density. Probability and disintegration claims
below are made only when that marginal density is positive and finite. -/
noncomputable def sourceDominatedReferenceConditionalRowDensity
    (μ : Measure α) (f : α × β → ℝ≥0∞) (x : α) (y : β) : ℝ≥0∞ :=
  let q := sourceDominatedReferenceSecondMarginal μ f y
  if _h : 0 < q ∧ q < ∞ then f (x, y) / q else 0

noncomputable def sourceDominatedReferenceConditionalRow
    (μ : Measure α) (f : α × β → ℝ≥0∞) (y : β) : Measure α :=
  μ.withDensity (fun x => sourceDominatedReferenceConditionalRowDensity μ f x y)

/-- Tonelli identifies the second marginal of the joint measure with density
`f` relative to `μ.prod ν`, and the measure with the row-integral marginal
density relative to `ν`. -/
theorem sourceDominatedReference_map_snd_eq_withDensity_marginal
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.snd =
      ν.withDensity (sourceDominatedReferenceSecondMarginal μ f) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs]
  have hset : (Prod.snd : α × β → β) ⁻¹' s =
      (Set.univ : Set α) ×ˢ s := by
    ext z
    rcases z with ⟨x, y⟩
    simp
  rw [hset]
  rw [MeasureTheory.setLIntegral_prod_symm f (hf.aemeasurable.restrict)]
  simp [sourceDominatedReferenceSecondMarginal]

/-- The marginal density supplied by Tonelli is measurable. -/
theorem sourceDominatedReferenceSecondMarginal_measurable
    (μ : Measure α) (f : α × β → ℝ≥0∞) (hf : Measurable f) [SFinite μ] :
    Measurable (sourceDominatedReferenceSecondMarginal μ f) := by
  exact hf.lintegral_prod_left'

/-- The totalized row density is jointly measurable in both coordinates. -/
theorem sourceDominatedReferenceConditionalRowDensity_measurable
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : α × β =>
      sourceDominatedReferenceConditionalRowDensity μ f p.1 p.2) := by
  let q := sourceDominatedReferenceSecondMarginal μ f
  have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable μ f hf
  have hqProd : Measurable (fun p : α × β => q p.2) := hq.comp measurable_snd
  have hgood : MeasurableSet {p : α × β | 0 < q p.2 ∧ q p.2 < ∞} := by
    exact (measurableSet_lt measurable_const hqProd).inter
      (measurableSet_lt hqProd measurable_const)
  have hquot : Measurable (fun p : α × β => f p / q p.2) := hf.div hqProd
  have hmeas : Measurable (fun p : α × β =>
      if 0 < q p.2 ∧ q p.2 < ∞ then f p / q p.2 else 0) :=
    hquot.ite hgood measurable_const
  simpa [q, sourceDominatedReferenceConditionalRowDensity] using hmeas

/-- For each measurable event in the first coordinate, its conditional-row
mass is measurable as a function of the second coordinate. -/
theorem sourceDominatedReferenceConditionalRow_apply_measurable
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (A : Set α) (hA : MeasurableSet A) :
    Measurable (fun y => sourceDominatedReferenceConditionalRow μ f y A) := by
  have hDensity := sourceDominatedReferenceConditionalRowDensity_measurable μ f hf
  have hIntegrand := hDensity.indicator (hA.prod MeasurableSet.univ)
  have hFiber : Measurable (fun y =>
      ∫⁻ x, (A ×ˢ (Set.univ : Set β)).indicator
        (fun p : α × β => sourceDominatedReferenceConditionalRowDensity μ f p.1 p.2)
        (x, y) ∂μ) := hIntegrand.lintegral_prod_left'
  have hEq : (fun y => sourceDominatedReferenceConditionalRow μ f y A) =
      (fun y =>
        ∫⁻ x, (A ×ˢ (Set.univ : Set β)).indicator
          (fun p : α × β => sourceDominatedReferenceConditionalRowDensity μ f p.1 p.2)
          (x, y) ∂μ) := by
    funext y
    rw [sourceDominatedReferenceConditionalRow, withDensity_apply _ hA,
      ← lintegral_indicator hA]
    congr 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hEq]
  exact hFiber

/-- If the product-density measure is a probability law, its row-integral
marginal density defines a probability law relative to the second reference
measure. -/
theorem sourceDominatedReferenceMarginal_isProbabilityMeasure
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    IsProbabilityMeasure
      (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)) := by
  rw [← sourceDominatedReference_map_snd_eq_withDensity_marginal μ ν f hf]
  infer_instance

/-- The row-integral marginal density is positive almost everywhere under
the probability measure it defines. -/
theorem sourceDominatedReferenceMarginal_pos_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
      0 < sourceDominatedReferenceSecondMarginal μ f y := by
  rw [ae_withDensity_iff
    (sourceDominatedReferenceSecondMarginal_measurable μ f hf)]
  filter_upwards [] with y hy
  rcases eq_or_ne (sourceDominatedReferenceSecondMarginal μ f y) 0 with hzero | hzero
  · exact (hy hzero).elim
  · exact lt_of_le_of_ne bot_le (Ne.symm hzero)

/-- Under a probability product-density law, the row-integral density is
finite almost everywhere with respect to the second reference measure. -/
theorem sourceDominatedReferenceSecondMarginal_lt_top_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    ∀ᵐ y ∂ν,
      sourceDominatedReferenceSecondMarginal μ f y < ∞ := by
  have hmarginal : IsProbabilityMeasure
      (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)) :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure μ ν f hf
  have htotal : ∫⁻ y, sourceDominatedReferenceSecondMarginal μ f y ∂ν = 1 := by
    rw [← setLIntegral_univ,
      ← withDensity_apply (sourceDominatedReferenceSecondMarginal μ f)
        MeasurableSet.univ]
    exact measure_univ
  exact ae_lt_top (sourceDominatedReferenceSecondMarginal_measurable μ f hf)
    (by rw [htotal]; exact ENNReal.one_ne_top)

/-- On every fiber with positive finite marginal density, normalizing the
joint density gives a probability measure, independently of the chosen
reference measure. -/
theorem sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    (μ : Measure α) (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (y : β) (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞) :
    IsProbabilityMeasure (sourceDominatedReferenceConditionalRow μ f y) := by
  refine ⟨?_⟩
  rw [sourceDominatedReferenceConditionalRow,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp [sourceDominatedReferenceConditionalRowDensity, hyPos, hyFinite]
  have hrow : Measurable (fun x : α => f (x, y)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.2 (ne_of_gt hyPos))]
  dsimp [sourceDominatedReferenceSecondMarginal]
  exact ENNReal.mul_inv_cancel (ne_of_gt hyPos) (ne_of_lt hyFinite)

set_option linter.unusedSectionVars false
/-- For a probability law dominated by a product reference measure, the
normalized conditional row is a probability measure for almost every value
under the marginal law. -/
theorem sourceDominatedReferenceConditionalRow_isProbabilityMeasure_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
      IsProbabilityMeasure (sourceDominatedReferenceConditionalRow μ f y) := by
  have hpos := sourceDominatedReferenceMarginal_pos_ae μ ν f hf
  have hfinite : ∀ᵐ y ∂ν.withDensity
      (sourceDominatedReferenceSecondMarginal μ f),
      sourceDominatedReferenceSecondMarginal μ f y < ∞ := by
    rw [ae_withDensity_iff
      (sourceDominatedReferenceSecondMarginal_measurable μ f hf)]
    filter_upwards [sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf]
      with y hy _
    exact hy
  filter_upwards [hpos, hfinite] with y hyPos hyFinite
  exact sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    μ f hf y hyPos hyFinite

/-- On a positive finite fiber, multiplying the conditional mass of an event
by the marginal density recovers the joint row density on that event. This is
the common dominated-measure ratio formula. -/
theorem sourceDominatedReferenceConditionalRow_apply_mul_marginal
    (μ : Measure α) (f : α × β → ℝ≥0∞) (y : β)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞)
    (A : Set α) (hA : MeasurableSet A) :
    sourceDominatedReferenceSecondMarginal μ f y *
        sourceDominatedReferenceConditionalRow μ f y A =
      ∫⁻ x in A, f (x, y) ∂μ := by
  rw [sourceDominatedReferenceConditionalRow,
    withDensity_apply _ hA]
  simp [sourceDominatedReferenceConditionalRowDensity, hyPos, hyFinite]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.2 (ne_of_gt hyPos))]
  dsimp [sourceDominatedReferenceSecondMarginal]
  calc
    (∫⁻ x, f (x, y) ∂μ) *
        ((∫⁻ x in A, f (x, y) ∂μ) * (∫⁻ x, f (x, y) ∂μ)⁻¹) =
      (∫⁻ x in A, f (x, y) ∂μ) *
        ((∫⁻ x, f (x, y) ∂μ) * (∫⁻ x, f (x, y) ∂μ)⁻¹) := by ac_rfl
    _ = ∫⁻ x in A, f (x, y) ∂μ := by
      have hqPos : 0 < ∫⁻ x, f (x, y) ∂μ := hyPos
      have hqFinite : (∫⁻ x, f (x, y) ∂μ) < ∞ := hyFinite
      rw [ENNReal.mul_inv_cancel (ne_of_gt hqPos) (ne_of_lt hqFinite)]
      simp
set_option linter.unusedSectionVars true

/-- The row ratio identity holds for almost every second-coordinate value
with respect to the second reference measure, including zero-mass rows where
the chosen totalization is the zero measure. -/
theorem sourceDominatedReferenceConditionalRow_apply_mul_marginal_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (A : Set α) (hA : MeasurableSet A) :
    ∀ᵐ y ∂ν,
      sourceDominatedReferenceSecondMarginal μ f y *
        sourceDominatedReferenceConditionalRow μ f y A =
      ∫⁻ x in A, f (x, y) ∂μ := by
  filter_upwards [sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf]
    with y hyFinite
  by_cases hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y
  · exact sourceDominatedReferenceConditionalRow_apply_mul_marginal
      μ f y hyPos hyFinite A hA
  · have hyZero : sourceDominatedReferenceSecondMarginal μ f y = 0 :=
      le_antisymm (le_of_not_gt hyPos) bot_le
    have hfull : (∫⁻ x, f (x, y) ∂μ) = 0 := by
      simpa [sourceDominatedReferenceSecondMarginal] using hyZero
    have hrow : sourceDominatedReferenceConditionalRow μ f y A = 0 := by
      simp [sourceDominatedReferenceConditionalRow,
        sourceDominatedReferenceConditionalRowDensity, hyZero]
    have hset : (∫⁻ x in A, f (x, y) ∂μ) = 0 := by
      apply le_antisymm
      · exact (setLIntegral_le_lintegral A (fun x => f (x, y))).trans
          (le_of_eq hfull)
      · exact bot_le
    simp [hyZero, hrow, hset]

/-- Disintegration on measurable rectangles: the product-density law of
`A×B` equals the integral over B of the marginal density times the
conditional-row probability of A. -/
theorem sourceDominatedReference_rectangle_disintegration
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (A : Set α) (hA : MeasurableSet A) (B : Set β) (hB : MeasurableSet B) :
    ((μ.prod ν).withDensity f) (A ×ˢ B) =
      ∫⁻ y in B,
        sourceDominatedReferenceSecondMarginal μ f y *
          sourceDominatedReferenceConditionalRow μ f y A ∂ν := by
  rw [withDensity_apply _ (hA.prod hB)]
  calc
    ∫⁻ z in A ×ˢ B, f z ∂μ.prod ν =
        ∫⁻ y in B, ∫⁻ x in A, f (x, y) ∂μ ∂ν :=
      setLIntegral_prod_symm f (hf.aemeasurable.restrict)
    _ = ∫⁻ y in B,
        sourceDominatedReferenceSecondMarginal μ f y *
          sourceDominatedReferenceConditionalRow μ f y A ∂ν := by
      apply setLIntegral_congr_fun_ae hB
      filter_upwards [sourceDominatedReferenceConditionalRow_apply_mul_marginal_ae
        μ ν f hf A hA] with y hy _
      exact hy.symm

/-- The row density is measurable in its first variable. -/
theorem sourceDominatedReferenceConditionalRow_density_measurable
    (μ : Measure α) (f : α × β → ℝ≥0∞) (hf : Measurable f) (y : β) :
    Measurable (fun x =>
      if _h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
          sourceDominatedReferenceSecondMarginal μ f y < ∞ then
        f (x, y) / sourceDominatedReferenceSecondMarginal μ f y else 0) := by
  by_cases h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞
  · simp [h]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  · simp [h]

/-- The common marginal-density theorem specializes to finite discrete
coordinates with counting measure. -/
theorem sourceDominatedReference_finiteCounting_marginal
    {m n : ℕ} (f : Fin m × Fin n → ℝ≥0∞) (hf : Measurable f) :
    (((Measure.count : Measure (Fin m)).prod Measure.count).withDensity f).map
        Prod.snd =
      Measure.count.withDensity
        (sourceDominatedReferenceSecondMarginal (Measure.count : Measure (Fin m)) f) := by
  exact sourceDominatedReference_map_snd_eq_withDensity_marginal
    (Measure.count : Measure (Fin m)) Measure.count f hf

/-- In the finite discrete case, positive finite fibers normalize to
conditional probability measures by the shared theorem. -/
theorem sourceDominatedReference_finiteCounting_row_probability
    {m n : ℕ} (f : Fin m × Fin n → ℝ≥0∞) (hf : Measurable f) (j : Fin n)
    (hpos : 0 < sourceDominatedReferenceSecondMarginal
      (Measure.count : Measure (Fin m)) f j)
    (hfinite : sourceDominatedReferenceSecondMarginal
      (Measure.count : Measure (Fin m)) f j < ∞) :
    IsProbabilityMeasure
      (sourceDominatedReferenceConditionalRow
        (Measure.count : Measure (Fin m)) f j) :=
  sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    (Measure.count : Measure (Fin m)) f hf j hpos hfinite

/-- The same marginal-density theorem specializes to the Lebesgue reference
measure on both real coordinates. -/
theorem sourceDominatedReference_lebesgue_marginal
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ((volume.prod volume).withDensity f).map Prod.snd =
      volume.withDensity
        (sourceDominatedReferenceSecondMarginal volume f) := by
  exact sourceDominatedReference_map_snd_eq_withDensity_marginal
    volume volume f hf

/-- On Lebesgue reference fibers, the same normalization theorem gives a
conditional probability measure whenever the marginal density is positive
and finite. -/
theorem sourceDominatedReference_lebesgue_row_probability
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hpos : 0 < sourceDominatedReferenceSecondMarginal volume f y)
    (hfinite : sourceDominatedReferenceSecondMarginal volume f y < ∞) :
    IsProbabilityMeasure (sourceDominatedReferenceConditionalRow volume f y) :=
  sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    volume f hf y hpos hfinite

end ProSto.Conditioning
