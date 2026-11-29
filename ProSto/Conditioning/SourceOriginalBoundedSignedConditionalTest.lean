import ProSto.Conditioning.ConditionalKernelOriginalSpace
import ProSto.Conditioning.SourceConditionalSupportRepairOriginal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! For bounded real tests the disintegration proof at lines 1161–1162 of
ch-conditionnement.tex subtracts the conditional expectations and kernel
averages of the two nonnegative parts, on the original probability space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning
variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

private theorem nonnegative_real_part
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hj : P.map (fun ω => (Y ω,X ω)) = (P.map Y) ⊗ₘ K)
    (g : E → ℝ) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun ω => g (X ω)) P) :
    P[(fun ω => g (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => ∫ x, g x ∂K (Y ω) := by
  have hnn : 0 ≤ᵐ[P] (fun ω => g (X ω)) := Eventually.of_forall (fun ω => hn (X ω))
  have hp := conditionalKernel_original_condLExp P X Y hX hY K hj
    (fun x => ENNReal.ofReal (g x)) hg.ennreal_ofReal
  have hr := condLExp_ofReal (MeasurableSpace.comap Y inferInstance) hi hnn
  filter_upwards [hp,hr,condExp_nonneg hnn (m := MeasurableSpace.comap Y inferInstance)] with ω hp hr hnω
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hg.aestronglyMeasurable]
  exact (ENNReal.toReal_ofReal hnω).symm.trans (congrArg ENNReal.toReal (hr.symm.trans hp))

/-- The original-space bounded signed identity from setwise disintegration,
together with the pointwise decomposition of its kernel integral. -/
theorem source_original_bounded_signed_conditional_test
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hr : ∀ (A : Set E) (B : Set F), MeasurableSet A → MeasurableSet B →
      P {ω | X ω ∈ A ∧ Y ω ∈ B} = ∫⁻ y in B, K y A ∂P.map Y)
    (φ : E → ℝ) (hφ : Measurable φ) (hb : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    let f := fun x => max (φ x) 0
    let g := fun x => max (-φ x) 0
    (∀ y, (∫ x, φ x ∂K y) = (∫ x, f x ∂K y) - ∫ x, g x ∂K y) ∧
    (P[(fun ω => f (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => ∫ x, f x ∂K (Y ω)) ∧
    (P[(fun ω => g (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => ∫ x, g x ∂K (Y ω)) ∧
    P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => ∫ x, φ x ∂K (Y ω) := by
  intro f g
  obtain ⟨C,hC⟩ := hb
  have hj : P.map (fun ω => (Y ω,X ω)) = (P.map Y) ⊗ₘ K := by
    apply Measure.ext_prod
    intro B A hB hA
    rw [Measure.map_apply (hY.prodMk hX) (hB.prod hA),Measure.compProd_apply_prod hB hA,← hr A B hA hB]
    congr 1
    ext ω
    exact and_comm
  have hφP : Integrable (fun ω => φ (X ω)) P :=
    Integrable.of_bound (hφ.comp hX).aestronglyMeasurable C
      (Eventually.of_forall (fun ω => hC (X ω)))
  have hφK (y : F) : Integrable φ (K y) := Integrable.of_bound hφ.aestronglyMeasurable C
    (Eventually.of_forall hC)
  have hsub (x : E) : f x - g x = φ x := max_zero_sub_max_neg_zero_eq_self _
  have hiK (y : F) : (∫ x, φ x ∂K y) = (∫ x, f x ∂K y) - ∫ x, g x ∂K y := by
    rw [← integral_sub (hφK y).pos_part (hφK y).neg_part]
    exact integral_congr_ae (Eventually.of_forall (fun x => (hsub x).symm))
  have hp := nonnegative_real_part P X Y hX hY K hj f (hφ.max measurable_const)
    (fun x => le_max_right _ _) hφP.pos_part
  have hn := nonnegative_real_part P X Y hX hY K hj g (hφ.neg.max measurable_const)
    (fun x => le_max_right _ _) hφP.neg_part
  refine ⟨hiK,hp,hn,?_⟩
  have he : (fun ω => φ (X ω)) =
      (fun ω => f (X ω)) - (fun ω => g (X ω)) := funext (fun ω => (hsub (X ω)).symm)
  rw [he]
  exact (condExp_sub hφP.pos_part hφP.neg_part (MeasurableSpace.comap Y inferInstance)).trans
    ((hp.sub hn).trans (Eventually.of_forall (fun ω => (hiK (Y ω)).symm)))

/-- Applied to the actual kernel transported from the chosen Borel real
coding, every bounded measurable real test has the stated conditional mean. -/
theorem source_bounded_signed_test_transported_conditional_kernel
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : Measurable X) (hY : Measurable Y)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) (z₀ : D) :
    let ρ := P.map (fun ω => (Y ω,(h (X ω) : ℝ)))
    let _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff
        (hY.prodMk (measurable_subtype_coe.comp (h.measurable.comp hX))).aemeasurable).mpr inferInstance
    let K := transportedConditionalKernel ρ z₀ D hD h
    ∀ (φ : E → ℝ), Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω => ∫ x, φ x ∂K (Y ω) := by
  intro ρ hρ K φ hφ hb
  let _ : IsProbabilityMeasure ρ := hρ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hK,_,hr⟩ :=
    source_original_conditional_support_repair_and_transport P X Y hX hY D hD h z₀
  let _ : IsMarkovKernel K := hK
  exact (source_original_bounded_signed_conditional_test P X Y hX hY K hr φ hφ hb).2.2.2

end ProSto.Conditioning
