import ProSto.Conditioning.ConditionalKernelRectangleDisintegration
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Enforcing the support of a conditional kernel

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1113–1118.
Assume explicitly that the joint law gives full mass to `F × D` and choose
`z₀ ∈ D`. The rectangle disintegration implies `Q_y(D)=1` almost everywhere.
The source then replaces `Q_y` by `δ_{z₀}` on the measurable exceptional
set, obtaining a probability kernel supported on `D` everywhere and the same
composition-product measure.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The exceptional set on which the conditional measure does not give full
mass to `D`. -/
def conditionalKernelSupportException
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) : Set F :=
  {y | conditionalProbabilityKernel ρ z₀ y D < 1}

theorem measurable_conditionalKernelSupportException
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) :
    MeasurableSet (conditionalKernelSupportException ρ z₀ D) := by
  exact (measurableSet_Iio.preimage
    (measurable_conditionalStieltjesMeasure_apply ρ z₀ D hD))

/-- The disintegration identity and `ρ(F×Dᶜ)=0` imply zero integrated
conditional mass on the complement of `D`. -/
theorem lintegral_conditionalKernel_compl_eq_zero
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    ∫⁻ y, conditionalProbabilityKernel ρ z₀ y Dᶜ
      ∂jointFirstMarginal ρ = 0 := by
  calc
    ∫⁻ y, conditionalProbabilityKernel ρ z₀ y Dᶜ ∂jointFirstMarginal ρ =
        ∫⁻ y in (Set.univ : Set F), conditionalProbabilityKernel ρ z₀ y Dᶜ
          ∂jointFirstMarginal ρ := (setLIntegral_univ _).symm
    _ = conditionalSectionMeasure ρ z₀ Set.univ Dᶜ :=
      (conditionalSectionMeasure_apply ρ z₀ MeasurableSet.univ hD.compl).symm
    _ = jointSectionMeasure ρ Set.univ Dᶜ := by
      exact congrArg (fun μ : Measure ℝ => μ Dᶜ)
        (jointSectionMeasure_eq_conditionalSectionMeasure ρ z₀ MeasurableSet.univ).symm
    _ = ρ (Set.univ ×ˢ Dᶜ) :=
      jointSectionMeasure_apply ρ MeasurableSet.univ hD.compl
    _ = 0 := hSupport

/-- Almost every conditional measure gives mass one to `D`. -/
theorem ae_conditionalKernel_mass_eq_one
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      conditionalProbabilityKernel ρ z₀ y D = 1 := by
  have hzero := lintegral_conditionalKernel_compl_eq_zero ρ z₀ D hD hSupport
  have hcompl :=
    (lintegral_eq_zero_iff (measurable_conditionalStieltjesMeasure_apply
      ρ z₀ Dᶜ hD.compl)).1 hzero
  filter_upwards [hcompl] with y hy
  have : IsProbabilityMeasure (conditionalProbabilityKernel ρ z₀ y) :=
    (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y
  have hDmass : conditionalProbabilityKernel ρ z₀ y D =
      conditionalProbabilityKernel ρ z₀ y Set.univ :=
    measure_of_measure_compl_eq_zero hy
  simpa using hDmass

/-- The exceptional set is null, by the almost-everywhere mass-one property. -/
theorem conditionalKernelSupportException_null
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    jointFirstMarginal ρ (conditionalKernelSupportException ρ z₀ D) = 0 := by
  have hAE := ae_conditionalKernel_mass_eq_one ρ z₀ D hD hSupport
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hAE] with y hy
  change ¬ conditionalProbabilityKernel ρ z₀ y D < 1
  exact not_lt_of_ge (le_of_eq hy.symm)

/-- Replace the conditional measures on the exceptional set by the point mass
`δ_{z₀}`, as in the source. -/
noncomputable def supportModifiedConditionalKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) : Kernel F ℝ := by
  classical
  exact ⟨fun y => if y ∈ conditionalKernelSupportException ρ z₀ D
      then Measure.dirac z₀ else conditionalProbabilityKernel ρ z₀ y,
    Measure.measurable_of_measurable_coe _ fun C hC => by
      classical
      have hN : MeasurableSet {y : F | conditionalProbabilityKernel ρ z₀ y D < 1} :=
        measurableSet_Iio.preimage
          (measurable_conditionalStieltjesMeasure_apply ρ z₀ D hD)
      have hEval : (fun y =>
          (if y ∈ conditionalKernelSupportException ρ z₀ D
            then Measure.dirac z₀ else conditionalProbabilityKernel ρ z₀ y) C) =
          fun y => if conditionalProbabilityKernel ρ z₀ y D < 1
            then Measure.dirac z₀ C else conditionalProbabilityKernel ρ z₀ y C := by
        funext y
        by_cases hy : conditionalProbabilityKernel ρ z₀ y D < 1 <;>
          simp [conditionalKernelSupportException, hy]
      rw [hEval]
      exact Measurable.ite hN
        (measurable_const : Measurable (fun _ : F => Measure.dirac z₀ C))
        ((conditionalProbabilityKernel ρ z₀).measurable_coe hC)⟩

theorem supportModifiedConditionalKernel_isMarkovKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) :
    IsMarkovKernel (supportModifiedConditionalKernel ρ z₀ D hD) := by
  classical
  refine ⟨fun y => ?_⟩
  change IsProbabilityMeasure (if y ∈ conditionalKernelSupportException ρ z₀ D
    then Measure.dirac z₀ else conditionalProbabilityKernel ρ z₀ y)
  by_cases hy : y ∈ conditionalKernelSupportException ρ z₀ D
  · rw [ite_eq_left hy]
    exact Measure.dirac.isProbabilityMeasure
  · rw [ite_eq_right hy]
    exact (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y

theorem supportModifiedConditionalKernel_apply_D
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (hz₀ : z₀ ∈ D)
    (y : F) :
    supportModifiedConditionalKernel ρ z₀ D hD y D = 1 := by
  classical
  let N := conditionalKernelSupportException ρ z₀ D
  by_cases hy : y ∈ N
  · change (if y ∈ N then Measure.dirac z₀ else conditionalProbabilityKernel ρ z₀ y) D = 1
    rw [ite_eq_left hy, Measure.dirac_apply' z₀ hD]
    simp [hz₀]
  · have hnot : ¬ conditionalProbabilityKernel ρ z₀ y D < 1 := hy
    have : IsProbabilityMeasure (conditionalProbabilityKernel ρ z₀ y) :=
      (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y
    have hle : conditionalProbabilityKernel ρ z₀ y D ≤ 1 :=
      (measure_mono (subset_univ D)).trans_eq measure_univ
    change (if y ∈ N then Measure.dirac z₀ else conditionalProbabilityKernel ρ z₀ y) D = 1
    rw [ite_eq_right hy]
    exact le_antisymm hle (le_of_not_gt hnot)

/-- The replacement changes the kernel only on a marginal-null set, hence does
not change the joint composition-product measure. -/
theorem supportModifiedConditionalKernel_compProd_eq
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    jointFirstMarginal ρ ⊗ₘ supportModifiedConditionalKernel ρ z₀ D hD = ρ := by
  let : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  let : IsMarkovKernel (conditionalProbabilityKernel ρ z₀) :=
    conditionalProbabilityKernel_isMarkovKernel ρ z₀
  let : IsMarkovKernel (supportModifiedConditionalKernel ρ z₀ D hD) :=
    supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD
  let : IsFiniteKernel (conditionalProbabilityKernel ρ z₀) := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    have : IsProbabilityMeasure (conditionalProbabilityKernel ρ z₀ y) :=
      (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y
    simp
  let : IsFiniteKernel (supportModifiedConditionalKernel ρ z₀ D hD) := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    have : IsProbabilityMeasure (supportModifiedConditionalKernel ρ z₀ D hD y) :=
      (supportModifiedConditionalKernel_isMarkovKernel ρ z₀ D hD).isProbabilityMeasure y
    simp
  have hAE : conditionalProbabilityKernel ρ z₀ =ᵐ[jointFirstMarginal ρ]
      supportModifiedConditionalKernel ρ z₀ D hD := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (conditionalKernelSupportException_null ρ z₀ D hD hSupport)] with y hy
    simp [supportModifiedConditionalKernel, hy]
  calc
    jointFirstMarginal ρ ⊗ₘ supportModifiedConditionalKernel ρ z₀ D hD =
        jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀ :=
      (Measure.compProd_congr hAE).symm
    _ = ρ := (jointMeasure_eq_firstMarginal_compProd ρ z₀).symm

end ProSto.Conditioning
