import ProSto.Martingales.DoobDecompositionExistence
import ProSto.Martingales.DoobDecompositionUniqueness
import ProSto.Martingales.DoobSubmartingaleCompensator
import ProSto.Martingales.DoobBracketCompensatedSquareMartingale
import ProSto.Martingales.DoobBracketL2BoundedEquivalence

/-!
# Source Doob decomposition, compensator and oblique bracket

Source: `ch-martingales.tex:doobdecomp`. The canonical conditional-increment
sum is shared between existence, uniqueness and the increasing compensator.
The square-martingale bracket is identified with precisely that sum.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

/-- Full clause(i), including uniqueness and the compensated process X−A. -/
theorem doobDecomposition_source_exists_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) μ)
    (ha : ∀ n, StronglyMeasurable[ℱ n] (X n)) :
    let A := doobExistencePredictablePart ℱ μ X
    let M := doobExistenceMartingalePart ℱ μ X
    A 0 = 0 ∧ M 0 = 0 ∧ (∀ n, Integrable (A n) μ) ∧
    (∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) ∧ Martingale M ℱ μ ∧
    (∀ n ω, X n ω = X 0 ω + M n ω + A n ω) ∧
    Martingale (fun n ω => X n ω - A n ω) ℱ μ ∧
    (∀ M' A' : ℕ → Ω → ℝ, Martingale M' ℱ μ →
      (∀ n, StronglyMeasurable[ℱ n] (A' (n + 1))) → A' 0 = 0 →
      (∀ n, X n =ᵐ[μ] fun ω => X 0 ω + M' n ω + A' n ω) →
      ∀ n, A' n =ᵐ[μ] A n ∧ M' n =ᵐ[μ] M n) := by
  obtain ⟨hA0, hM0, hAi, _, _, _, hAp, hM, hdec⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ X hi ha
  have hconst : Martingale (fun _ : ℕ => X 0) ℱ μ := by
    refine ⟨fun n => (ha 0).mono (ℱ.mono (Nat.zero_le n)), ?_⟩
    intro i j hij
    exact Filter.Eventually.of_forall (fun ω => congrFun
      (condExp_of_stronglyMeasurable (ℱ.le i)
        ((ha 0).mono (ℱ.mono (Nat.zero_le i))) (hi 0)) ω)
  have hcomp : Martingale
      (fun n ω => X n ω - doobExistencePredictablePart ℱ μ X n ω) ℱ μ := by
    convert hM.add hconst using 1
    funext n ω
    simp only [Pi.add_apply, doobExistenceMartingalePart]
    ring
  refine ⟨hA0, hM0, hAi, hAp, hM, hdec, hcomp, ?_⟩
  intro M' A' hm hp hz hd n
  constructor
  · exact doobPredictableComponent_unique ℱ X M' A' hi hm hp hz hd n
  · exact doobMartingaleComponent_unique ℱ X M' A' hi hm hp hz hd n

/-- Clause(ii), for the same source compensator as in clause(i). -/
theorem doobDecomposition_source_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) :
    ∀ᵐ ω ∂μ,
      Monotone (fun n => doobExistencePredictablePart ℱ μ X n ω) ∧
      (∀ n, 0 ≤ doobExistencePredictablePart ℱ μ X n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (doobExistencePredictablePart ℱ μ X n ω))
        atTop (𝓝 (doobPredictableCandidateInfinity (μ := μ) ℱ X ω)) := by
  filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ X hX,
    doobPredictableCandidate_tendsto_infinity_ae ℱ X hX] with ω hm ht
  exact ⟨hm.1, hm.2, ht⟩

/-- Clause(iii): the bracket is the square's actual compensator, with both
source sum formulas, the extended expectation identity and L² equivalence. -/
theorem doobDecomposition_source_bracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∀ n, obliqueBracket ℱ μ M n =ᵐ[μ]
      doobExistencePredictablePart ℱ μ (fun k ω => M k ω ^ 2) n) ∧
    Martingale (obliqueBracketCompensatedSquare ℱ μ M) ℱ μ ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧
      (∀ n, 0 ≤ obliqueBracket ℱ μ M n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) atTop
        (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω))) ∧
    ((∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ) =
      (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
        (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ)) ∧
    (UniformSecondMomentBound μ M ↔
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M)) := by
  refine ⟨?_, martingale_obliqueBracketCompensatedSquare ℱ M hM hL2, ?_,
    lintegral_obliqueBracketInfinity_eq_sup_moment_sub_initial ℱ M hM hL2,
    martingaleL2Bounded_iff_obliqueBracketInfinity_memL1 ℱ M hM hL2⟩
  · intro n
    have hall := ae_all_iff.mpr (fun k =>
      obliqueBracketIncrement_eq_condExp_square_sub ℱ M hM hL2 k)
    filter_upwards [hall] with ω hω
    simp only [obliqueBracket, doobExistencePredictablePart, Finset.sum_apply]
    change (∑ k ∈ Finset.range n, obliqueBracketIncrement ℱ μ M k ω) =
      ∑ k ∈ Finset.range n, μ[(fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2) | ℱ k] ω
    exact Finset.sum_congr rfl (fun k _ => hω k)
  · filter_upwards [obliqueBracket_increasing_and_nonneg_ae ℱ M,
      obliqueBracketENNReal_tendsto_infinity_ae ℱ M] with ω hm ht
    exact ⟨hm.1, hm.2, ht⟩

end ProSto.Martingales
