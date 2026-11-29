import ProSto.Martingales.DoobBracketMonotoneConvergence
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Source Wald proof: stopping multiplies each increment by the predictable
survival indicator, so the oblique bracket commutes with stopping. -/
open MeasureTheory
open scoped BigOperators
namespace ProSto.Martingales

theorem wald_stopped_increment {Ω : Type*} (M : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (k : ℕ) (ω : Ω) :
    stoppedProcess M T (k+1) ω - stoppedProcess M T k ω =
      {ω | (k : WithTop ℕ) < T ω}.indicator
        (fun ω => M (k+1) ω - M k ω) ω := by
  by_cases h : (k : WithTop ℕ) < T ω
  · have hnext : ((k+1 : ℕ) : WithTop ℕ) ≤ T ω := by
      cases hT : T ω with
      | top => simp
      | coe t => have ht : k < t := by simpa [hT] using h
                 change ((k+1 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ)
                 exact_mod_cast (Nat.succ_le_iff.mpr ht)
    rw [stoppedProcess_eq_of_le (u := M) (i := k+1) hnext, stoppedProcess_eq_of_le (u := M) (i := k) h.le]
    simp [h]
  · have hle : T ω ≤ (k : WithTop ℕ) := le_of_not_gt h
    rw [stoppedProcess_eq_of_ge (u := M) (i := k+1) (hle.trans (by simp)),
      stoppedProcess_eq_of_ge (u := M) (i := k) hle]
    simp [h]

theorem wald_survival_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | (k : WithTop ℕ) < T ω} := by
  convert (hT k).compl using 1
  ext ω
  simp

theorem wald_stopped_bracket_increment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (k : ℕ) :
    obliqueBracketIncrement ℱ μ (stoppedProcess M T) k =ᵐ[μ]
      {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k) := by
  have hi := ((hL2 (k+1)).sub (hL2 k)).integrable_sq
  have heq : (fun ω => (stoppedProcess M T (k+1) ω -
      stoppedProcess M T k ω)^2) =
      {ω | (k : WithTop ℕ) < T ω}.indicator
        (fun ω => (M (k+1) ω - M k ω)^2) := by
    funext ω
    rw [wald_stopped_increment]
    by_cases h : (k : WithTop ℕ) < T ω <;> simp [h]
  unfold obliqueBracketIncrement
  rw [heq]
  exact condExp_indicator hi (wald_survival_measurable ℱ hT k)

theorem wald_stopped_sum_increment {Ω : Type*} (B : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess B T n ω = B 0 ω +
      ∑ k ∈ Finset.range n, {ω | (k : WithTop ℕ) < T ω}.indicator
        (fun ω => B (k+1) ω - B k ω) ω := by
  induction n with
  | zero => simp [stoppedProcess_eq_of_le (show (0 : WithTop ℕ) ≤ T ω from bot_le)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h := wald_stopped_increment B T n ω
    linarith

theorem wald_stopped_bracket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (n : ℕ) :
    obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n := by
  have hi := ae_all_iff.2 (fun k => wald_stopped_bracket_increment ℱ M hL2 hT k)
  filter_upwards [hi] with ω hω
  rw [wald_stopped_sum_increment]
  simp only [obliqueBracket, Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hω k]
  congr 1
  funext x
  simp [Finset.sum_range_succ]

end ProSto.Martingales
