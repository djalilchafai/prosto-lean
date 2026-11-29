import ProSto.Conditioning.ConditionalKernelStieltjesMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Rectangle identity for the conditional distribution kernel

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1095–1110.
The argument is kept in source order: first the rectangle identity for
rational lower half-lines, then for each fixed first-coordinate set extend
the two finite measures from rational lower half-lines to all Borel sets by
π–λ, and finally extend equality from measurable rectangles to the product
σ-algebra by a second π–λ argument. The support and uniqueness conclusions
following line 1110 are not included.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The probability kernel `y ↦ Q_y` assembled from the canonical Stieltjes
measures of the previous module. -/
noncomputable def conditionalProbabilityKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) : Kernel F ℝ :=
  ⟨conditionalStieltjesMeasure ρ z₀,
    Measure.measurable_of_measurable_coe _ fun C hC =>
      measurable_conditionalStieltjesMeasure_apply ρ z₀ C hC⟩

theorem conditionalProbabilityKernel_isMarkovKernel
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) :
    IsMarkovKernel (conditionalProbabilityKernel ρ z₀) :=
  ⟨conditionalStieltjesMeasure_isProbabilityMeasure ρ z₀⟩

/-- On rational thresholds the real-threshold Stieltjes extension returns the
modified rational density itself. -/
theorem modifiedConditionalCDF_atRat
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) (r : ℚ) :
    modifiedConditionalDistributionFunction ρ z₀ y (r : ℝ) =
      modifiedRationalHalfLineCDF ρ z₀ y r := by
  change (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀).stieltjesFunction y r = _
  exact ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunction_eq
    (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀) y r

/-- The source's rectangle identity for rational lower half-lines. This is the
RN identity followed by the CDF identity for `Q_y`. -/
theorem jointMeasure_rectangle_Iic
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    {B : Set F} (hB : MeasurableSet B) (r : ℚ) :
    ρ (B ×ˢ Set.Iic (r : ℝ)) =
      ∫⁻ y in B, conditionalProbabilityKernel ρ z₀ y (Set.Iic (r : ℝ))
        ∂jointFirstMarginal ρ := by
  calc
    ρ (B ×ˢ Set.Iic (r : ℝ)) =
        ∫⁻ y in B, ENNReal.ofReal (modifiedRationalHalfLineCDF ρ z₀ y r)
          ∂jointFirstMarginal ρ :=
      modifiedRationalHalfLineCDF_rn_integral ρ z₀ hB r
    _ = ∫⁻ y in B, conditionalProbabilityKernel ρ z₀ y (Set.Iic (r : ℝ))
          ∂jointFirstMarginal ρ := by
      apply setLIntegral_congr_fun hB
      intro y hy
      change ENNReal.ofReal (modifiedRationalHalfLineCDF ρ z₀ y r) =
        conditionalStieltjesMeasure ρ z₀ y (Set.Iic (r : ℝ))
      rw [conditionalStieltjesMeasure_Iic, modifiedConditionalCDF_atRat]

/-- The measure on the second coordinate obtained by restricting the joint
law to `B × ℝ` and projecting to `ℝ`. -/
noncomputable def jointSectionMeasure
    (ρ : Measure (F × ℝ)) (B : Set F) : Measure ℝ :=
  (ρ.restrict (B ×ˢ (Set.univ : Set ℝ))).map Prod.snd

/-- For fixed `B`, integrate the conditional law over the restricted first
marginal. -/
noncomputable def conditionalSectionMeasure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (B : Set F) : Measure ℝ :=
  (jointFirstMarginal ρ).restrict B |>.bind (conditionalProbabilityKernel ρ z₀)

theorem jointSectionMeasure_apply
    (ρ : Measure (F × ℝ)) {B : Set F} (_hB : MeasurableSet B)
    {C : Set ℝ} (hC : MeasurableSet C) :
    jointSectionMeasure ρ B C = ρ (B ×ˢ C) := by
  rw [jointSectionMeasure, Measure.map_apply measurable_snd hC,
    Measure.restrict_apply (measurable_snd hC)]
  congr 1
  ext p
  simp [and_comm]

theorem conditionalSectionMeasure_apply
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    {B : Set F} (_hB : MeasurableSet B) {C : Set ℝ} (hC : MeasurableSet C) :
    conditionalSectionMeasure ρ z₀ B C =
      ∫⁻ y in B, conditionalProbabilityKernel ρ z₀ y C ∂jointFirstMarginal ρ := by
  rw [conditionalSectionMeasure, Measure.bind_apply hC
    (conditionalProbabilityKernel ρ z₀).aemeasurable]

theorem jointFirstMarginal_apply
    (ρ : Measure (F × ℝ)) {B : Set F} (hB : MeasurableSet B) :
    jointFirstMarginal ρ B = ρ (B ×ˢ (Set.univ : Set ℝ)) := by
  rw [jointFirstMarginal, Measure.map_apply measurable_fst hB]
  congr 1
  ext p
  simp

/-- The rational lower half-lines that generate the Borel σ-algebra of ℝ. -/
def rationalIicPiSystem : Set (Set ℝ) :=
  ⋃ r : ℚ, {Set.Iic (r : ℝ)}

theorem rationalIicPiSystem_isPiSystem : IsPiSystem (rationalIicPiSystem : Set (Set ℝ)) :=
  Real.isPiSystem_Iic_rat

theorem rationalIicPiSystem_generatesBorel :
    borel ℝ = MeasurableSpace.generateFrom rationalIicPiSystem :=
  Real.borel_eq_generateFrom_Iic_rat

/-- First π–λ step from the source: for each measurable `B`, the projected
restriction of `ρ` equals the integral of `Q_y` over `B` on every Borel set. -/
theorem jointSectionMeasure_eq_conditionalSectionMeasure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    {B : Set F} (hB : MeasurableSet B) :
    jointSectionMeasure ρ B = conditionalSectionMeasure ρ z₀ B := by
  classical
  letI : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel (conditionalProbabilityKernel ρ z₀) :=
    conditionalProbabilityKernel_isMarkovKernel ρ z₀
  have hRational (r : ℚ) :
      jointSectionMeasure ρ B (Set.Iic (r : ℝ)) =
        conditionalSectionMeasure ρ z₀ B (Set.Iic (r : ℝ)) := by
    rw [jointSectionMeasure_apply ρ hB (measurableSet_Iic),
      conditionalSectionMeasure_apply ρ z₀ hB measurableSet_Iic]
    exact jointMeasure_rectangle_Iic ρ z₀ hB r
  have hUniv : jointSectionMeasure ρ B Set.univ =
      conditionalSectionMeasure ρ z₀ B Set.univ := by
    calc
      jointSectionMeasure ρ B Set.univ = ρ (B ×ˢ (Set.univ : Set ℝ)) :=
        jointSectionMeasure_apply ρ hB MeasurableSet.univ
      _ = jointFirstMarginal ρ B := (jointFirstMarginal_apply ρ hB).symm
      _ = conditionalSectionMeasure ρ z₀ B Set.univ := by
        rw [conditionalSectionMeasure_apply ρ z₀ hB MeasurableSet.univ]
        calc
          jointFirstMarginal ρ B = ∫⁻ y in B, (1 : ℝ≥0∞)
              ∂jointFirstMarginal ρ := by simp
          _ = ∫⁻ y in B, conditionalProbabilityKernel ρ z₀ y Set.univ
                ∂jointFirstMarginal ρ := by
            apply setLIntegral_congr_fun hB
            intro y hy
            exact measure_univ.symm
  letI : IsFiniteMeasure (jointSectionMeasure ρ B) := by
    refine ⟨?_⟩
    calc
      jointSectionMeasure ρ B Set.univ = ρ (B ×ˢ (Set.univ : Set ℝ)) :=
        jointSectionMeasure_apply ρ hB MeasurableSet.univ
      _ ≤ ρ Set.univ := measure_mono (by
        intro p hp
        exact Set.mem_univ p)
      _ < ∞ := measure_lt_top ρ Set.univ
  have hBasic : ∀ s ∈ rationalIicPiSystem,
      jointSectionMeasure ρ B s = conditionalSectionMeasure ρ z₀ B s := by
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨r, hr⟩
    simp only [Set.mem_singleton_iff] at hr
    subst s
    exact hRational r
  exact MeasureTheory.ext_of_generate_finite rationalIicPiSystem
    rationalIicPiSystem_generatesBorel rationalIicPiSystem_isPiSystem
    hBasic hUniv

/-- Equality on measurable rectangles, after the fixed-`B` extension in the
preceding theorem. -/
theorem jointMeasure_rectangle_eq_compProd
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    {B : Set F} (hB : MeasurableSet B) {C : Set ℝ} (hC : MeasurableSet C) :
    ρ (B ×ˢ C) =
      (jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀) (B ×ˢ C) := by
  letI : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel (conditionalProbabilityKernel ρ z₀) :=
    conditionalProbabilityKernel_isMarkovKernel ρ z₀
  letI : SFinite (jointFirstMarginal ρ) := inferInstance
  letI : IsFiniteKernel (conditionalProbabilityKernel ρ z₀) := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    haveI : IsProbabilityMeasure (conditionalProbabilityKernel ρ z₀ y) :=
      (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y
    simp
  calc
    ρ (B ×ˢ C) = jointSectionMeasure ρ B C :=
      (jointSectionMeasure_apply ρ hB hC).symm
    _ = conditionalSectionMeasure ρ z₀ B C := by
      exact congrArg (fun μ : Measure ℝ => μ C)
        (jointSectionMeasure_eq_conditionalSectionMeasure ρ z₀ hB)
    _ = ∫⁻ y in B, conditionalProbabilityKernel ρ z₀ y C ∂jointFirstMarginal ρ :=
      conditionalSectionMeasure_apply ρ z₀ hB hC
    _ = (jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀) (B ×ˢ C) :=
      (Measure.compProd_apply_prod hB hC).symm

/-- The joint law is the first marginal followed by the conditional kernel.
The final equality uses the second π–λ step, now on measurable rectangles in
`F × ℝ`. -/
theorem jointMeasure_eq_firstMarginal_compProd
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) :
    ρ = jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀ := by
  classical
  letI : IsProbabilityMeasure (jointFirstMarginal ρ) := by
    dsimp [jointFirstMarginal]
    infer_instance
  letI : IsMarkovKernel (conditionalProbabilityKernel ρ z₀) :=
    conditionalProbabilityKernel_isMarkovKernel ρ z₀
  letI : SFinite (jointFirstMarginal ρ) := inferInstance
  letI : IsFiniteKernel (conditionalProbabilityKernel ρ z₀) := by
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    intro y
    haveI : IsProbabilityMeasure (conditionalProbabilityKernel ρ z₀ y) :=
      (conditionalProbabilityKernel_isMarkovKernel ρ z₀).isProbabilityMeasure y
    simp
  have hRect : ∀ s ∈ image2 (· ×ˢ ·)
      {s : Set F | MeasurableSet s} {t : Set ℝ | MeasurableSet t},
      ρ s = (jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀) s := by
    intro s hs
    rcases hs with ⟨B, hB, C, hC, rfl⟩
    exact jointMeasure_rectangle_eq_compProd ρ z₀ hB hC
  have hUniv : ρ Set.univ =
      (jointFirstMarginal ρ ⊗ₘ conditionalProbabilityKernel ρ z₀) Set.univ := by
    simpa using hRect Set.univ (by
      exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩)
  exact MeasureTheory.ext_of_generate_finite
    (image2 (· ×ˢ ·) {s : Set F | MeasurableSet s}
      {t : Set ℝ | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod hRect hUniv

end ProSto.Conditioning
