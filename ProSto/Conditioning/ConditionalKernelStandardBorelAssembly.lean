import ProSto.Conditioning.ConditionalKernelExistence
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option linter.style.haveILetI false

/-!
# Standard-Borel assembly of the source conditional-law theorem

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1014–1162.
The proof first represents the standard-Borel value space as a Borel subset
of `ℝ`, then applies the rational-CDF/Radon–Nikodym/Stieltjes construction
and transports the resulting kernel back. This module performs that
representation and the measure transports around the real-valued assembly.
It does not use `Measure.condKernel`.

Mathlib's `HasGaussianLaw`-style distinction is irrelevant here: the input is
the joint probability measure itself. Countable π-generators are retained as
explicit data for the source's uniqueness step.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

variable {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]

/-- A real-coordinate representation of a joint law on `F × E`. -/
noncomputable def realRepresentedJointMeasure (μ : Measure (F × E))
    (D : Set ℝ) (h : E ≃ᵐ D) : Measure (F × ℝ) :=
  μ.map (jointSupportEmbedding (F := F) D h)

theorem realRepresentedJointMeasure_isProbability
    (μ : Measure (F × E)) [IsProbabilityMeasure μ]
    (D : Set ℝ) (h : E ≃ᵐ D) :
    IsProbabilityMeasure (realRepresentedJointMeasure μ D h) := by
  change IsProbabilityMeasure (μ.map (jointSupportEmbedding (F := F) D h))
  infer_instance

/-- The transported joint law assigns zero mass to the complement of the
real representation's support. -/
theorem realRepresentedJointMeasure_support_null
    (μ : Measure (F × E)) (D : Set ℝ)
    (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    realRepresentedJointMeasure μ D h ((Set.univ : Set F) ×ˢ Dᶜ) = 0 := by
  let ψ := jointSupportEmbedding (F := F) D h
  have hψ := jointSupportEmbedding_measurableEmbedding (F := F) D hD h
  rw [realRepresentedJointMeasure, Measure.map_apply hψ.measurable
    (MeasurableSet.univ.prod hD.compl)]
  have hpre : ψ ⁻¹' (Set.univ ×ˢ Dᶜ) = ∅ := by
    ext p
    rcases p with ⟨y, x⟩
    simp [ψ, jointSupportEmbedding, supportCoordinate, (h x).property]
  rw [hpre, measure_empty]

/-- Pulling back the represented measure recovers the original joint law. -/
theorem realRepresentedJointMeasure_pullback
    (μ : Measure (F × E)) (D : Set ℝ)
    (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    jointMeasureOnSupport (realRepresentedJointMeasure μ D h) D h = μ := by
  let ψ := jointSupportEmbedding (F := F) D h
  have hψ := jointSupportEmbedding_measurableEmbedding (F := F) D hD h
  change (μ.map ψ).comap ψ = μ
  exact hψ.comap_map μ

/-- The first marginal is unchanged by the real-coordinate representation. -/
theorem realRepresentedJointMeasure_firstMarginal
    (μ : Measure (F × E)) (D : Set ℝ)
    (hD : MeasurableSet D) (h : E ≃ᵐ D) :
    jointFirstMarginal (realRepresentedJointMeasure μ D h) = μ.map Prod.fst := by
  let ψ := jointSupportEmbedding (F := F) D h
  have hψ := jointSupportEmbedding_measurableEmbedding (F := F) D hD h
  rw [jointFirstMarginal, realRepresentedJointMeasure]
  rw [Measure.map_map measurable_fst hψ.measurable]
  congr 1

/-- The full standard-Borel existence and bounded conditional-expectation
conclusion. The kernel is obtained by the source construction on the real
representation and pulled back to `E`; the joint law and first marginal are
then transported back explicitly. -/
theorem loicond_standardBorel_exists
    (μ : Measure (F × E)) [IsProbabilityMeasure μ]
    [StandardBorelSpace E] :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      μ = (μ.map Prod.fst) ⊗ₘ K ∧
      (∀ (φ : E → ℝ), Measurable φ → (∃ c : ℝ, ∀ x, ‖φ x‖ ≤ c) →
        μ[(fun p : F × E => φ p.2) |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ]
          fun p => ∫ x, φ x ∂K p.1) := by
  obtain ⟨D, hD, ⟨h⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv E
  classical
  have hENonempty : Nonempty E := by
    by_contra hEmpty
    have hUnivEmpty : (Set.univ : Set (F × E)) = ∅ := by
      ext p
      exact (hEmpty ⟨p.2⟩).elim
    have hμZero : μ Set.univ = 0 := by rw [hUnivEmpty, measure_empty]
    have hμOne : μ Set.univ = 1 := measure_univ
    rw [hμZero] at hμOne
    norm_num at hμOne
  letI : Nonempty E := hENonempty
  let x₀ : E := Classical.choice hENonempty
  let z₀ : ℝ := (h x₀).1
  have hz₀ : z₀ ∈ D := (h x₀).2
  let ρ := realRepresentedJointMeasure μ D h
  letI : IsProbabilityMeasure ρ := realRepresentedJointMeasure_isProbability μ D h
  have hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0 :=
    realRepresentedJointMeasure_support_null μ D hD h
  obtain ⟨K, hK, hJoint, hCE⟩ :=
    loicond_kernel_exists_on_borel_support ρ z₀ D hD hz₀ h hSupport
  refine ⟨K, hK, ?_, ?_⟩
  · calc
      μ = jointMeasureOnSupport ρ D h :=
        (realRepresentedJointMeasure_pullback μ D hD h).symm
      _ = jointFirstMarginal ρ ⊗ₘ K := hJoint
      _ = (μ.map Prod.fst) ⊗ₘ K := by
        rw [realRepresentedJointMeasure_firstMarginal μ D hD h]
  · intro φ hφ hBound
    have hCE' := hCE φ hφ hBound
    rw [realRepresentedJointMeasure_pullback μ D hD h] at hCE'
    exact hCE'

/-- Uniqueness of a standard-Borel conditional kernel follows from the
source's countable π-generator argument once both kernels satisfy the same
rectangle disintegration identity. -/
theorem loicond_standardBorel_unique
    (μ : Measure (F × E)) [IsProbabilityMeasure μ]
    [StandardBorelSpace E]
    (K K' : Kernel F E) [IsMarkovKernel K] [IsMarkovKernel K']
    (hJoint : μ = (μ.map Prod.fst) ⊗ₘ K)
    (hJoint' : μ = (μ.map Prod.fst) ⊗ₘ K') :
    ∀ᵐ y ∂(μ.map Prod.fst), K y = K' y := by
  letI : IsProbabilityMeasure (μ.map Prod.fst) := inferInstance
  letI : SFinite (μ.map Prod.fst) := inferInstance
  letI : IsFiniteKernel K := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    haveI : IsProbabilityMeasure (K y) := ‹IsMarkovKernel K›.isProbabilityMeasure y
    simp
  letI : IsFiniteKernel K' := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    haveI : IsProbabilityMeasure (K' y) := ‹IsMarkovKernel K'›.isProbabilityMeasure y
    simp
  have hRect : ∀ ⦃A : Set E⦄, MeasurableSet A →
      ∀ ⦃B : Set F⦄, MeasurableSet B →
        (∫⁻ y in B, K y A ∂μ.map Prod.fst) =
          ∫⁻ y in B, K' y A ∂μ.map Prod.fst := by
    intro A hA B hB
    calc
      (∫⁻ y in B, K y A ∂μ.map Prod.fst) =
          ((μ.map Prod.fst) ⊗ₘ K) (B ×ˢ A) :=
        (Measure.compProd_apply_prod hB hA).symm
      _ = μ (B ×ˢ A) :=
        (congrArg (fun m : Measure (F × E) => m (B ×ˢ A)) hJoint).symm
      _ = ((μ.map Prod.fst) ⊗ₘ K') (B ×ˢ A) :=
        congrArg (fun m : Measure (F × E) => m (B ×ˢ A)) hJoint'
      _ = ∫⁻ y in B, K' y A ∂μ.map Prod.fst :=
        Measure.compProd_apply_prod hB hA
  let inter : Finset ℕ → Set E := fun t =>
    t.inf (fun i => MeasurableSpace.natGeneratingSequence E i)
  let C : Set (Set E) := Set.range inter
  letI : Countable C := Set.countable_range _
  have hGen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · calc
        ‹MeasurableSpace E› =
            MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence E)) :=
          (MeasurableSpace.generateFrom_natGeneratingSequence E).symm
        _ ≤ MeasurableSpace.generateFrom C :=
          MeasurableSpace.generateFrom_mono fun s hs => by
            obtain ⟨i, rfl⟩ := hs
            exact ⟨{i}, by simp [inter]⟩
    · exact MeasurableSpace.generateFrom_le fun s hs => by
        rcases hs with ⟨t, rfl⟩
        induction t using Finset.induction_on with
        | empty => simp [inter]
        | @insert i t hi ih =>
            simpa [inter, Finset.inf_insert, hi, ih] using
              (MeasurableSpace.measurableSet_natGeneratingSequence (α := E) i).inter ih
  have hPi : IsPiSystem C := by
    intro s hs t ht hne
    rcases hs with ⟨u, rfl⟩
    rcases ht with ⟨v, rfl⟩
    refine ⟨u ∪ v, ?_⟩
    change (u ∪ v).inf (fun i => MeasurableSpace.natGeneratingSequence E i) =
      u.inf (fun i => MeasurableSpace.natGeneratingSequence E i) ⊓
        v.inf (fun i => MeasurableSpace.natGeneratingSequence E i)
    exact Finset.inf_union
  exact loicond_kernel_unique_ae (μ.map Prod.fst) K K' C hGen hPi hRect

end ProSto.Conditioning
