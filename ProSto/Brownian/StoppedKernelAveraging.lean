import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded conditional-average identity from restrictions of a future
law to a finite-time event and arbitrary stopped-past events. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProSto.Brownian

private theorem restricted_joint_product {Ω E V : Type*} (G : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (hG : G ≤ mΩ)
    (H : Set Ω) (x : Ω → E) (hx : Measurable[G] x) (y : Ω → V) (hy : Measurable y)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (hLaw : ∀ A : Set Ω, MeasurableSet[G] A →
      (P.restrict (A ∩ H)).map y = P (A ∩ H) • μ)
    (A : Set Ω) (hA : MeasurableSet[G] A) :
    (P.restrict (A ∩ H)).map (fun ω => (x ω,y ω)) =
      ((P.restrict (A ∩ H)).map x).prod μ := by
  have hx' := hx.mono hG le_rfl
  apply Measure.ext_prod
  intro S V hS hV
  have h := congrArg (fun ν : Measure _ => ν V) (hLaw (x ⁻¹' S ∩ A) ((hx hS).inter hA))
  rw [Measure.map_apply hy hV,Measure.restrict_apply (hy hV),Measure.smul_apply,smul_eq_mul] at h
  rw [Measure.map_apply (hx'.prodMk hy) (hS.prod hV),Measure.restrict_apply ((hx'.prodMk hy) (hS.prod hV)),
    Measure.prod_prod,Measure.map_apply hx' hS,Measure.restrict_apply (hx' hS)]
  simp only [mk_preimage_prod]
  simpa only [inter_assoc,inter_left_comm,inter_comm] using h

/-- The finite-event survival indicator stays inside the original conditional
expectation. No division by the mass of that event is required. -/
theorem stopped_kernel_bounded_average {Ω E V : Type*} (G : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    (H : Set Ω) (hH : MeasurableSet[G] H) (x : Ω → E) (hx : Measurable[G] x)
    (y : Ω → V) (hy : AEMeasurable y P) (μ : Measure V) [IsProbabilityMeasure μ]
    (hLaw : ∀ A : Set Ω, MeasurableSet[G] A → (P.restrict (A ∩ H)).map y = P (A ∩ H) • μ)
    (k : E × V → ℝ) (hk : Measurable k) (C : ℝ) (hC : ∀ p, ‖k p‖ ≤ C) :
    P[H.indicator (fun ω => k (x ω,y ω)) | G] =ᵐ[P]
      H.indicator (fun ω => ∫ v, k (x ω,v) ∂μ) := by
  classical
  let z := hy.mk y
  have hz : Measurable z := hy.measurable_mk
  have hYZ : y =ᵐ[P] z := hy.ae_eq_mk
  have hlz (A : Set Ω) (hA : MeasurableSet[G] A) : (P.restrict (A ∩ H)).map z = P (A ∩ H) • μ :=
    (Measure.map_congr (ae_restrict_of_ae hYZ.symm)).trans (hLaw A hA)
  let g : E → ℝ := fun e => ∫ v, k (e,v) ∂μ
  have hgm : Measurable g := hk.stronglyMeasurable.integral_prod_right'.measurable
  have hgb (e : E) : ‖g e‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (fun v => hC (e,v)))
  have hx' := hx.mono hG le_rfl
  have hi : Integrable (fun ω => k (x ω,z ω)) P := Integrable.of_bound
    (hk.comp (hx'.prodMk hz)).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  have hgi : Integrable (fun ω => g (x ω)) P :=
    Integrable.of_bound (hgm.comp hx').aestronglyMeasurable C (Eventually.of_forall fun _ => hgb _)
  have hcong : H.indicator (fun ω => k (x ω,y ω)) =ᵐ[P] H.indicator (fun ω => k (x ω,z ω)) := by
    filter_upwards [hYZ] with ω hω
    by_cases h : ω ∈ H <;> simp [h,hω]
  refine (condExp_congr_ae hcong).trans ?_
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hG (hi.indicator (hG _ hH))
    (fun _ _ _ => (hgi.indicator (hG _ hH)).integrableOn) _
    ((hgm.comp hx).indicator hH).stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  rw [setIntegral_indicator (hG _ hH),setIntegral_indicator (hG _ hH)]
  let Q := P.restrict (A ∩ H)
  have hj := restricted_joint_product G P hG H x hx z hz μ hlz A hA
  have hki : Integrable k ((Q.map x).prod μ) :=
    Integrable.of_bound hk.aestronglyMeasurable C (Eventually.of_forall hC)
  change (∫ ω, g (x ω) ∂Q) = ∫ ω, k (x ω,z ω) ∂Q
  calc
    _ = ∫ e, g e ∂Q.map x := (integral_map hx'.aemeasurable hgm.aestronglyMeasurable).symm
    _ = ∫ p, k p ∂(Q.map x).prod μ := (integral_prod k hki).symm
    _ = ∫ p, k p ∂Q.map (fun ω => (x ω,z ω)) := by rw [hj]
    _ = _ := integral_map (hx'.prodMk hz).aemeasurable hk.aestronglyMeasurable

end ProSto.Brownian
