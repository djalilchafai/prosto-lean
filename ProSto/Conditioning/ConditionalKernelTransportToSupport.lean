import ProSto.Conditioning.ConditionalKernelSupportModification
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Transport of the conditional kernel to a measurable support

Source: `ch-conditionnement.tex`, lines 1119–1125. After the preceding
exceptional-set modification, this file pulls the modified `Q_y` back along
the measurable equivalence from `E` to the subtype `D`. It derives pointwise
probability support from the modified kernel and transports its preserved
composition-product identity to obtain the rectangle formula for `(Y,X)`.
Uniqueness and conditional-expectation statements are handled separately.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

variable {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]

/-- The real coordinate of the measurable equivalence `E ≃ᵐ D`. -/
def supportCoordinate (D : Set ℝ) (h : E ≃ᵐ D) : E → ℝ :=
  fun x => (h x).1

/-- The embedding of the `(Y,X)` space into the `(Y,Z)` space. -/
def jointSupportEmbedding (D : Set ℝ) (h : E ≃ᵐ D) : F × E → F × ℝ :=
  fun p => (p.1, supportCoordinate D h p.2)

theorem supportCoordinate_measurableEmbedding
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    MeasurableEmbedding (supportCoordinate D h) := by
  exact (MeasurableEmbedding.subtype_coe hD).comp h.measurableEmbedding

theorem jointSupportEmbedding_measurableEmbedding
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    MeasurableEmbedding (jointSupportEmbedding (F := F) D h) := by
  change MeasurableEmbedding
    (Prod.map (id : F → F) (supportCoordinate D h))
  exact MeasurableEmbedding.prodMap MeasurableEmbedding.id
    (supportCoordinate_measurableEmbedding D hD h)

/-- Pull the real-valued conditional kernel back to `E` by the measurable
embedding `x ↦ h x`. On measurable `A`, its value is exactly `Q_y(h(A))`. -/
noncomputable def conditionalKernelOnSupport
    (Q : Kernel F ℝ) (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    Kernel F E where
  toFun y := (Q y).comap (supportCoordinate D h)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hf := supportCoordinate_measurableEmbedding D hD h
    have hEval : (fun y => (Q y).comap (supportCoordinate D h) A) =
        fun y => Q y (supportCoordinate D h '' A) := by
      funext y
      exact hf.comap_apply (Q y) A
    rw [hEval]
    exact Q.measurable_coe (hf.measurableSet_image' hA)

/-- Evaluation of the transported kernel is the source formula `Q_y(h(A))`,
where `h(A)` is viewed inside `ℝ`. -/
theorem conditionalKernelOnSupport_apply
    (Q : Kernel F ℝ) (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (y : F) {A : Set E} (hA : MeasurableSet A) :
    conditionalKernelOnSupport Q D hD h y A =
      Q y (supportCoordinate D h '' A) := by
  change (Q y).comap (supportCoordinate D h) A = _
  exact (supportCoordinate_measurableEmbedding D hD h).comap_apply (Q y) A

theorem supportCoordinate_range
    (D : Set ℝ) (h : E ≃ᵐ D) :
    Set.range (supportCoordinate D h) = D := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (h x).2
  · intro hz
    obtain ⟨x, hx⟩ := h.surjective ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- If every real kernel measure is supported on `D`, its pullback is a
probability kernel on `E`. -/
theorem conditionalKernelOnSupport_isMarkovKernel
    (Q : Kernel F ℝ) [IsMarkovKernel Q]
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (hSupport : ∀ y, Q y D = 1) :
    IsMarkovKernel (conditionalKernelOnSupport Q D hD h) := by
  refine ⟨fun y => ?_⟩
  have hRangeAE : ∀ᵐ z ∂Q y, z ∈ Set.range (supportCoordinate D h) := by
    rw [supportCoordinate_range D h]
    change D ∈ ae (Q y)
    exact (mem_ae_iff_prob_eq_one hD).2 (hSupport y)
  exact (supportCoordinate_measurableEmbedding D hD h).isProbabilityMeasure_comap
    hRangeAE

/-- The source transports the kernel after replacing it on the exceptional
set. This is the source-facing kernel on `E`. -/
noncomputable def transportedConditionalKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D) : Kernel F E :=
  conditionalKernelOnSupport (supportModifiedConditionalKernel ρ z₀ D hD) D hD h

/-- The modified kernel has full support on `D` at every base point, hence its
transport to `E` is a probability kernel. -/
theorem transportedConditionalKernel_isMarkovKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (hz₀ : z₀ ∈ D) (h : E ≃ᵐ D) :
    IsMarkovKernel (transportedConditionalKernel ρ z₀ D hD h) := by
  let QD := supportModifiedConditionalKernel ρ z₀ D hD
  haveI : IsMarkovKernel QD := supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  apply conditionalKernelOnSupport_isMarkovKernel QD D hD h
  intro y
  exact supportModifiedConditionalKernel_apply_D ρ z₀ D hD hz₀ y

/-- The source-level transport kernel evaluates on `A` by evaluating the
modified real kernel on `h(A)`. -/
theorem transportedConditionalKernel_apply
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (y : F) {A : Set E} (hA : MeasurableSet A) :
    transportedConditionalKernel ρ z₀ D hD h y A =
      supportModifiedConditionalKernel ρ z₀ D hD y
        (supportCoordinate D h '' A) := by
  exact conditionalKernelOnSupport_apply
    (supportModifiedConditionalKernel ρ z₀ D hD) D hD h y hA

/-- The joint source measure `(Y,Z)` pulled back along `h` is the joint measure
of `(Y,X)`. -/
noncomputable def jointMeasureOnSupport
    (ρ : Measure (F × ℝ)) (D : Set ℝ) (h : E ≃ᵐ D) : Measure (F × E) :=
  ρ.comap (jointSupportEmbedding (F := F) D h)

/-- The support identity makes the pullback of the joint law a probability
measure on `F × E`. -/
theorem jointMeasureOnSupport_isProbabilityMeasure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ]
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    IsProbabilityMeasure (jointMeasureOnSupport ρ D h) := by
  let φ : F × E → F × ℝ := jointSupportEmbedding (F := F) D h
  have hφ : MeasurableEmbedding φ := jointSupportEmbedding_measurableEmbedding D hD h
  have hRange : Set.range φ = Set.univ ×ˢ D := by
    ext p
    rcases p with ⟨y, z⟩
    simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y', x⟩, hEq⟩
      have hz : supportCoordinate D h x = z := congrArg Prod.snd hEq
      exact hz ▸ (h x).2
    · intro hz
      obtain ⟨x, hx⟩ := h.surjective ⟨z, hz⟩
      refine ⟨(y, x), ?_⟩
      change (y, supportCoordinate D h x) = (y, z)
      exact congrArg (fun d : D => (y, (d : ℝ))) hx
  have hCompl : ρ (Set.univ ×ˢ D)ᶜ = 0 := by
    have hSets : (Set.univ ×ˢ D)ᶜ = (Set.univ : Set F) ×ˢ Dᶜ := by
      ext p
      rcases p with ⟨y, z⟩
      simp
    rw [hSets]
    exact hSupport
  have hMass : ρ (Set.univ ×ˢ D) = 1 := by
    simpa using measure_of_measure_compl_eq_zero hCompl
  have hRangeAE : ∀ᵐ p ∂ρ, p ∈ Set.range φ := by
    rw [hRange]
    change (Set.univ ×ˢ D) ∈ ae ρ
    exact (mem_ae_iff_prob_eq_one (MeasurableSet.univ.prod hD)).2 hMass
  exact hφ.isProbabilityMeasure_comap hRangeAE

/-- The transported joint measure and the transported kernel satisfy the
source's event formula on measurable rectangles. -/
theorem jointMeasureOnSupport_rectangle
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (h : E ≃ᵐ D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0)
    {B : Set F} (hB : MeasurableSet B) {A : Set E} (hA : MeasurableSet A) :
    jointMeasureOnSupport ρ D h (B ×ˢ A) =
      ∫⁻ y in B, transportedConditionalKernel ρ z₀ D hD h y A
        ∂jointFirstMarginal ρ := by
  let φ : F × E → F × ℝ := jointSupportEmbedding (F := F) D h
  let f : E → ℝ := supportCoordinate D h
  have hφ : MeasurableEmbedding φ := jointSupportEmbedding_measurableEmbedding D hD h
  have hf : MeasurableEmbedding f := supportCoordinate_measurableEmbedding D hD h
  let QD := supportModifiedConditionalKernel ρ z₀ D hD
  have hCompProd : jointFirstMarginal ρ ⊗ₘ QD = ρ :=
    supportModifiedConditionalKernel_compProd_eq ρ z₀ D hD hSupport
  letI : IsProbabilityMeasure (jointMeasureOnSupport ρ D h) :=
    jointMeasureOnSupport_isProbabilityMeasure ρ D hD h hSupport
  haveI : IsMarkovKernel QD := supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  have hImage : φ '' (B ×ˢ A) = B ×ˢ (f '' A) := by
    ext p
    rcases p with ⟨y, z⟩
    simp only [Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨⟨y', x⟩, ⟨hy, hx⟩, hEq⟩
      change (y', f x) = (y, z) at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hy, ⟨x, hx, rfl⟩⟩
    · rintro ⟨hy, x, hx, hz⟩
      refine ⟨(y, x), ⟨hy, hx⟩, ?_⟩
      change (y, f x) = (y, z)
      exact congrArg (fun t : ℝ => (y, t)) hz
  have hComap : jointMeasureOnSupport ρ D h (B ×ˢ A) = ρ (φ '' (B ×ˢ A)) :=
    Measure.comap_apply φ hφ.injective hφ.measurableSet_image' ρ (hB.prod hA)
  letI : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel QD := supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  letI : SFinite (jointFirstMarginal ρ) := inferInstance
  letI : IsFiniteKernel QD := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    haveI : IsProbabilityMeasure (QD y) :=
      (supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD).isProbabilityMeasure y
    simp
  calc
    jointMeasureOnSupport ρ D h (B ×ˢ A) = ρ (φ '' (B ×ˢ A)) := hComap
    _ = ρ (B ×ˢ (f '' A)) := by rw [hImage]
    _ = (jointFirstMarginal ρ ⊗ₘ QD) (B ×ˢ (f '' A)) :=
      congrArg (fun μ : Measure (F × ℝ) => μ (B ×ˢ (f '' A))) hCompProd.symm
    _ = ∫⁻ y in B, QD y (f '' A) ∂jointFirstMarginal ρ :=
      Measure.compProd_apply_prod hB (hf.measurableSet_image' hA)
    _ = ∫⁻ y in B, transportedConditionalKernel ρ z₀ D hD h y A
          ∂jointFirstMarginal ρ := by
      apply setLIntegral_congr_fun hB
      intro y hy
      exact (transportedConditionalKernel_apply ρ z₀ D hD h y hA).symm

end ProSto.Conditioning
