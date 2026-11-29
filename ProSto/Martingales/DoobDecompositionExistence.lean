import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The constructed discrete Doob decomposition

Source: `ch-martingales.tex:1345–1360`, with the verification in the proof
following `doobdecomp` and the explicit construction sketched at lines
1450–1460. For an adapted integrable process, this file defines the predictable
part as the finite sum of conditional expectations of successive increments,
and the martingale part as `Xₙ - X₀ - Aₙ`. It verifies integrability,
adaptation, predictability, and the martingale increment identity in that
order. Uniqueness is handled separately in `DoobDecompositionUniqueness`.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory BigOperators

namespace ProSto.Martingales

/-- The source's predictable component, summing conditional increments over
the indices `0,…,n-1`. -/
noncomputable def doobExistencePredictablePart
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k]

/-- The martingale part in the source's construction `Mₙ=Xₙ-X₀-Aₙ`. -/
noncomputable def doobExistenceMartingalePart
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => X n ω - X 0 ω - doobExistencePredictablePart ℱ μ X n ω

/-- The formula for the Doob decomposition has the stated zero initial values,
an integrable predictable part, and an integrable martingale part. The
martingale property is proved from the centered conditional increments in the
source construction. -/
theorem doobDecomposition_exists_from_conditional_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hXint : ∀ n, Integrable (X n) μ)
    (hXadapted : ∀ n, StronglyMeasurable[ℱ n] (X n)) :
    let A := doobExistencePredictablePart ℱ μ X
    let M := doobExistenceMartingalePart ℱ μ X
    A 0 = 0 ∧ M 0 = 0 ∧
      (∀ n, Integrable (A n) μ) ∧
      (∀ n, StronglyMeasurable[ℱ n] (A n)) ∧
      (∀ n, Integrable (M n) μ) ∧
      (∀ n, StronglyMeasurable[ℱ n] (M n)) ∧
      (∀ n, StronglyMeasurable[ℱ n] (A (n + 1))) ∧
      (Martingale M ℱ μ) ∧
      (∀ n ω, X n ω = X 0 ω + M n ω + A n ω) := by
  dsimp
  let A := doobExistencePredictablePart ℱ μ X
  let M := doobExistenceMartingalePart ℱ μ X
  have hIncrementInt (k : ℕ) :
      Integrable (fun ω => X (k + 1) ω - X k ω) μ :=
    (hXint (k + 1)).sub (hXint k)
  have hCondInt (k : ℕ) :
      Integrable (μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k]) μ := integrable_condExp
  have hCondMeas (k : ℕ) :
      StronglyMeasurable[ℱ k]
        (μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k]) := by
    exact stronglyMeasurable_condExp
  have hAint (n : ℕ) : Integrable (A n) μ := by
    dsimp [A, doobExistencePredictablePart]
    exact integrable_finsetSum' (Finset.range n) (fun k hk => hCondInt k)
  have hAmeas (n : ℕ) : StronglyMeasurable[ℱ n] (A n) := by
    dsimp [A, doobExistencePredictablePart]
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    exact (hCondMeas k).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hk)))
  have hA_pred (n : ℕ) : StronglyMeasurable[ℱ n] (A (n + 1)) := by
    dsimp [A, doobExistencePredictablePart]
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    exact (hCondMeas k).mono (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hMint (n : ℕ) : Integrable (M n) μ := by
    dsimp [M, doobExistenceMartingalePart]
    exact ((hXint n).sub (hXint 0)).sub (hAint n)
  have hMmeas (n : ℕ) : StronglyMeasurable[ℱ n] (M n) := by
    dsimp [M, doobExistenceMartingalePart]
    exact (hXadapted n).sub ((hXadapted 0).mono (ℱ.mono (by omega))) |>.sub (hAmeas n)
  have hA0 : A 0 = 0 := by simp [A, doobExistencePredictablePart]
  have hM0 : M 0 = 0 := by
    funext ω
    simp [M, doobExistenceMartingalePart, doobExistencePredictablePart]
  have hM_step (n : ℕ) :
      μ[(fun ω => M (n + 1) ω - M n ω) | ℱ n] =ᵐ[μ] 0 := by
    have hsum : A (n + 1) =ᵐ[μ]
        A n + μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] := by
      simp [A, doobExistencePredictablePart, Finset.sum_range_succ]
    have hMinc : (fun ω => M (n + 1) ω - M n ω) =ᵐ[μ]
        (fun ω => X (n + 1) ω - X n ω -
          μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] ω) := by
      filter_upwards [hsum] with ω hω
      dsimp [A, doobExistencePredictablePart] at hω
      dsimp [M, doobExistenceMartingalePart, A, doobExistencePredictablePart]
      rw [hω]
      ring
    let dX : Ω → ℝ := fun ω => X (n + 1) ω - X n ω
    have hCondSub := condExp_sub (hIncrementInt n) (hCondInt n) (ℱ n)
    have hCondId := condExp_of_stronglyMeasurable (ℱ.le n)
      (hCondMeas n) (hCondInt n)
    have hCondEq : μ[μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] | ℱ n] =ᵐ[μ]
        μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] :=
      Filter.Eventually.of_forall fun ω => congrFun hCondId ω
    have hce := condExp_congr_ae (m := ℱ n) hMinc
    have hsubeq : μ[(fun ω => dX ω - μ[dX | ℱ n] ω) | ℱ n] =ᵐ[μ]
        (fun ω => μ[dX | ℱ n] ω - μ[μ[dX | ℱ n] | ℱ n] ω) := by
      filter_upwards [hCondSub] with ω hω
      exact hω
    filter_upwards [hce, hsubeq, hCondEq] with ω hceω hsubω hCondω
    change μ[(fun ω => M (n + 1) ω - M n ω) | ℱ n] ω = 0
    rw [hceω, hsubω]
    rw [hCondω]
    ring
  have hMmart : Martingale M ℱ μ :=
    martingale_of_condExp_sub_eq_zero_nat (fun n => hMmeas n) hMint hM_step
  refine ⟨hA0, hM0, hAint, hAmeas, hMint, hMmeas, hA_pred, hMmart, ?_⟩
  intro n ω
  dsimp [M, doobExistenceMartingalePart]
  ring

end ProSto.Martingales
