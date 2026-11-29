import ProSto.Martingales.SnellSourceTheorem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The backward integrability and order estimates printed in the Snell proof. -/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_snell_backward_integrability (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ha : ∀ n, n ≤ N → StronglyMeasurable[F n] (X n))
    (hi : ∀ n, n ≤ N → Integrable (X n) P) :
    let Y := snellBackwardValue P F X N
    Y N = X N ∧ Integrable (Y N) P ∧
    ∀ n, n < N →
      Integrable (Y n) P ∧ Integrable (Y (n+1)) P ∧ StronglyMeasurable[F n] (Y n) ∧
      (∀ ω, P[Y (n+1) | F n] ω ≤ Y n ω) ∧
      (∫ ω, |Y n ω| ∂P) ≤ (∫ ω, |X n ω| ∂P) + (∫ ω, |P[Y (n+1) | F n] ω| ∂P) ∧
      (∫ ω, |X n ω| ∂P) + (∫ ω, |P[Y (n+1) | F n] ω| ∂P) ≤
        (∫ ω, |X n ω| ∂P) + (∫ ω, |Y (n+1) ω| ∂P) := by
  intro Y
  have hint := snellBackwardValue_integrable P F X N hi
  have hsuper := snellBackwardValue_supermartingale P F X N ha hi
  refine ⟨snellBackwardValue_eq_after P F X N N le_rfl, hint N, ?_⟩
  intro n hn
  have hrec : Y n = _ := snellBackwardValue_eq_before P F X N n hn
  have hiX := (hi n hn.le).abs
  have hiC : Integrable (fun ω => |P[Y (n+1) | F n] ω|) P := integrable_condExp.abs
  refine ⟨hint n, hint (n+1), hsuper.stronglyAdapted n, ?_, ?_,
    add_le_add_right (integral_abs_condExp_le (Y (n+1))) _⟩
  · intro ω
    rw [hrec]
    exact le_max_right _ _
  · rw [← integral_add hiX hiC]
    apply integral_mono (hint n).abs (hiX.add hiC)
    intro ω
    change |Y n ω| ≤ |X n ω| + |P[Y (n+1) | F n] ω|
    rw [hrec]
    change |max (X n ω) (P[Y (n+1) | F n] ω)| ≤ _
    rcases le_total (X n ω) (P[Y (n+1) | F n] ω) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (X n ω)]
    · rw [max_eq_left h]; linarith [abs_nonneg (P[Y (n+1) | F n] ω)]

theorem source_snell_backward_minimality (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X Z : ℕ → Ω → ℝ) (N : ℕ)
    (hi : ∀ n, n ≤ N → Integrable (X n) P) (hz : ∀ n, n ≤ N → Integrable (Z n) P)
    (hs : ∀ n, n < N → P[Z (n+1) | F n] ≤ᵐ[P] Z n)
    (hdom : ∀ n, n ≤ N → X n ≤ᵐ[P] Z n) :
    let Y := snellBackwardValue P F X N
    Y N = X N ∧ Y N ≤ᵐ[P] Z N ∧
    (∀ n, n < N → Y (n+1) ≤ᵐ[P] Z (n+1) →
      ∀ᵐ ω ∂P, P[Y (n+1) | F n] ω ≤ P[Z (n+1) | F n] ω ∧
        P[Z (n+1) | F n] ω ≤ Z n ω ∧ X n ω ≤ Z n ω ∧
        max (X n ω) (P[Y (n+1) | F n] ω) = Y n ω ∧ Y n ω ≤ Z n ω) ∧
    (∀ n, n ≤ N → Y n ≤ᵐ[P] Z n) := by
  intro Y
  have hend : Y N = X N := snellBackwardValue_eq_after P F X N N le_rfl
  refine ⟨hend, hend ▸ hdom N le_rfl, ?_, snellBackwardValue_le_supermartingale_majorant P F X Z N hi hz hs hdom⟩
  intro n hn he
  have hmono := condExp_mono (m := F n) (snellBackwardValue_integrable P F X N hi (n+1)) (hz _ hn) he
  filter_upwards [hmono,hs n hn,hdom n hn.le] with ω hcmp hsz hzx
  have hr := congrFun (snellBackwardValue_eq_before P F X N n hn) ω
  exact ⟨hcmp,hsz,hzx,hr.symm,hr.le.trans (max_le hzx (hcmp.trans hsz))⟩

end ProSto.Martingales
