import ProSto.Conditioning.SourceDiscreteObservationConditionalExpectationFormula
import Mathlib.Analysis.Real.Cardinality

/-! Source occurrence `ch-conditionnement.tex:claim-714-133`, lines 714–732.

This file specializes the countable-observation conditional-expectation formula
to indicators and records a source-faithful atomless example for the warning
that point-conditioning ratios need not have positive denominators. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- On a positive-mass observation fiber, the normalized indicator integral is
the real-valued conditional probability. -/
theorem source_discreteObservation_indicatorAverage_eq_conditionalProbability
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (A : Set Ω) (hA : MeasurableSet A)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    sourceDiscreteObservationFiberAverage P Y (Set.indicator A (fun _ : Ω => (1 : ℝ))) y =
      (P[A | {ω | Y ω = y}]).toReal := by
  let B : Set Ω := {ω | Y ω = y}
  have hB : MeasurableSet B := by
    exact measurableSet_eq_fun hY measurable_const
  have hBpos : 0 < P B := by simpa [B] using hy
  have hInt :
      ∫ ω in B, Set.indicator A (fun _ : Ω => (1 : ℝ)) ω ∂P =
        P.real (B ∩ A) := by
    rw [setIntegral_indicator hA, setIntegral_const]
    simp [smul_eq_mul]
  have hcond : (P[A | B]).toReal = P.real (B ∩ A) / P.real B := by
    rw [ProbabilityTheory.cond_apply hB P A, ENNReal.toReal_mul,
      ENNReal.toReal_inv, measureReal_def, measureReal_def]
    rw [div_eq_mul_inv]
    ring
  calc
    sourceDiscreteObservationFiberAverage P Y
        (Set.indicator A (fun _ : Ω => (1 : ℝ))) y =
        (∫ ω in B, Set.indicator A (fun _ : Ω => (1 : ℝ)) ω ∂P) / P.real B := by
          simp [sourceDiscreteObservationFiberAverage, B, hBpos]
    _ = P.real (B ∩ A) / P.real B := by rw [hInt]
    _ = (P[A | B]).toReal := hcond.symm

/-- For a countably-valued observation, conditional expectation of an event
indicator agrees almost everywhere with the sum of conditional event
probabilities over the actual observation range. -/
theorem source_discreteObservation_indicator_conditionalProbability_formula
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∃ h : ℝ → ℝ,
      Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) ∧
      Integrable (fun ω => h (Y ω)) P ∧
      (∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
        ∫ ω in B, h (Y ω) ∂P =
          ∫ ω in B, Set.indicator A (fun _ : Ω => (1 : ℝ)) ω ∂P) ∧
      (∀ y, 0 < P {ω | Y ω = y} →
        h y = (P[A | {ω | Y ω = y}]).toReal) ∧
      (∀ᵐ y ∂P.map Y,
        h y = sourceDiscreteObservationFiberAverageSum P Y
          (Set.indicator A (fun _ : Ω => (1 : ℝ))) y) := by
  have hX : Integrable (Set.indicator A (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  obtain ⟨h, hMeas, hInt, hTests, _, hMean, hMeanAE⟩ :=
    source_discreteObservation_conditionalExpectation_formula P Y hY hCount
      (Set.indicator A (fun _ : Ω => (1 : ℝ))) hX
  refine ⟨h, hMeas, hInt, ?_, ?_, hMeanAE⟩
  · intro B hB
    exact hTests B hB
  · intro y hy
    calc
      h y = sourceDiscreteObservationFiberAverage P Y
          (Set.indicator A (fun _ : Ω => (1 : ℝ))) y := by
        simpa [sourceDiscreteObservationFiberAverage, hy] using hMean y hy
      _ = (P[A | {ω | Y ω = y}]).toReal :=
        source_discreteObservation_indicatorAverage_eq_conditionalProbability
          P Y hY A hA y hy

/-- A uniform Lebesgue observation on `[0,1]` has no positive-mass point
fibers, so the discrete conditional-probability ratio has no denominator to
use at any value. -/
theorem source_nondiscrete_observation_can_have_all_point_masses_zero :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (∀ y : ℝ, P {x | x = y} = 0) ∧
      ¬ (Set.range (fun x : ℝ => x)).Countable := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let P : Measure ℝ := volume.restrict I
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp [P, I]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  refine ⟨P, hP, ?_, ?_⟩
  · intro y
    have hsingleton : P ({y} : Set ℝ) = 0 := by
      dsimp [P, I]
      rw [Measure.restrict_apply (measurableSet_singleton y)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    simpa only [Set.ofPred_eq_eq_singleton] using hsingleton
  · have hr : Set.range (fun x : ℝ => x) = Set.univ := by
      ext x
      simp
    rw [hr]
    exact Cardinal.not_countable_real

end ProSto.Conditioning
