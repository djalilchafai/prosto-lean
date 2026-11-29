import ProSto.Conditioning.ConditionalKernelExceptionalModification
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Conditional measures from the modified rational CDFs

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1078–1093.
For each `y`, take the canonical measure of the Stieltjes function `F_y`.
Mathlib's Stieltjes construction gives its probability normalization and its
values on `Iic t`. Measurability on all Borel sets is proved by Mathlib's
`measure_of_isPiSystem_of_isProbabilityMeasure`: the generating π-system is
explicitly the lower half-lines `Iic t`, their generated σ-algebra is Borel,
and the theorem's measurable-space induction is the π–λ/Dynkin step (empty
set, generators, complements, and disjoint countable unions). No conditional
measure or probability kernel is assumed as an input.
-/

open MeasureTheory Set
open scoped ENNReal Topology

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The probability measure associated by Mathlib's canonical Stieltjes
extension to the everywhere-defined CDF `F_y`. -/
noncomputable def conditionalStieltjesMeasure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) : Measure ℝ :=
  (modifiedConditionalDistributionFunction ρ z₀ y).measure

theorem conditionalStieltjesMeasure_isProbabilityMeasure
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) :
    IsProbabilityMeasure (conditionalStieltjesMeasure ρ z₀ y) := by
  dsimp [conditionalStieltjesMeasure, modifiedConditionalDistributionFunction]
  exact ProbabilityTheory.IsMeasurableRatCDF.instIsProbabilityMeasure_stieltjesFunction
    (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀) y

/-- The CDF identity `Q_y((−∞,t]) = F_y(t)` in the measure's ENNReal-valued
convention. -/
theorem conditionalStieltjesMeasure_Iic
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) (t : ℝ) :
    conditionalStieltjesMeasure ρ z₀ y (Set.Iic t) =
      ENNReal.ofReal (modifiedConditionalDistributionFunction ρ z₀ y t) := by
  simpa [conditionalStieltjesMeasure, modifiedConditionalDistributionFunction] using
    ProbabilityTheory.IsMeasurableRatCDF.measure_stieltjesFunction_Iic
      (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀) y t

/-- The source's π-system of lower half-lines, made explicit for the
π–λ/Dynkin extension to all Borel sets. -/
def conditionalStieltjesIicGenerator : Set (Set ℝ) :=
  Set.range (fun t : ℝ => Set.Iic t)

theorem conditionalStieltjesIicGenerator_isPiSystem :
    IsPiSystem (conditionalStieltjesIicGenerator : Set (Set ℝ)) := by
  exact isPiSystem_Iic

theorem conditionalStieltjesIicGenerator_generatesBorel :
    borel ℝ = MeasurableSpace.generateFrom conditionalStieltjesIicGenerator := by
  exact borel_eq_generateFrom_Iic ℝ

/-- For every Borel set `C`, the map `y ↦ Q_y(C)` is measurable. The cited
π-system and generator are the source's half-lines; Mathlib performs the
Dynkin closure step internally in `measure_of_isPiSystem_of_isProbabilityMeasure`.
-/
theorem measurable_conditionalStieltjesMeasure_apply
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (C : Set ℝ) (hC : MeasurableSet C) :
    Measurable (fun y => conditionalStieltjesMeasure ρ z₀ y C) := by
  have hCDF (t : ℝ) : Measurable fun y =>
      modifiedConditionalDistributionFunction ρ z₀ y t := by
    exact ProbabilityTheory.IsMeasurableRatCDF.measurable_stieltjesFunction
      (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀) t
  have hIic (S : Set ℝ) (hS : S ∈ conditionalStieltjesIicGenerator) :
      Measurable (fun y => conditionalStieltjesMeasure ρ z₀ y S) := by
    rcases hS with ⟨t, rfl⟩
    have hEq : (fun y => conditionalStieltjesMeasure ρ z₀ y (Set.Iic t)) =
        (fun y => ENNReal.ofReal (modifiedConditionalDistributionFunction ρ z₀ y t)) := by
      funext y
      exact conditionalStieltjesMeasure_Iic ρ z₀ y t
    rw [hEq]
    exact (hCDF t).ennreal_ofReal
  letI (y : F) : IsProbabilityMeasure (conditionalStieltjesMeasure ρ z₀ y) :=
    conditionalStieltjesMeasure_isProbabilityMeasure ρ z₀ y
  have hμ : Measurable (conditionalStieltjesMeasure ρ z₀) :=
    Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := conditionalStieltjesMeasure ρ z₀)
    conditionalStieltjesIicGenerator_generatesBorel
    conditionalStieltjesIicGenerator_isPiSystem
    hIic
  exact (MeasureTheory.Measure.measurable_measure
    (μ := conditionalStieltjesMeasure ρ z₀)).mp hμ C hC

end ProSto.Conditioning
