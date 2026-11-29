import Mathlib.Probability.Process.Filtration
import ProSto.Markov.SourceIntegerWalkToeplitz
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The simple integer walk has unit conditional absolute increments, for
any bias and any history at which the conditional expectation is taken. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProSto.Martingales

theorem archived_integer_walk_bounded_oscillations {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m) (X : ℕ → Ω → ℤ)
    (p : ℝ≥0∞) (_hp : p ≤ 1)
    (hl : ∀ n, HasLaw (fun ω => X (n+1) ω-X n ω) (Markov.integerWalkStepKernel p 0) P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, P[(fun w => |(X (n+1) w : ℝ) - X n w|) | F n] ω = 1 := by
  apply ae_all_iff.mpr
  intro n
  have hstep : ∀ᵐ ω ∂P, X (n+1) ω-X n ω=1 ∨ X (n+1) ω-X n ω= -1 := by
    apply ((hl n).ae_iff (p:=fun z : ℤ => z=1 ∨ z= -1) (by fun_prop)).mpr
    change ∀ᵐ z ∂(p • Measure.dirac (0+1:ℤ) + (1-p) • Measure.dirac (0-1:ℤ)), z=1 ∨ z= -1
    simp
    exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩
  have ha : (fun w => |(X (n+1) w : ℝ) - X n w|) =ᵐ[P] fun _ => 1 := by
    filter_upwards [hstep] with w hw
    rw [← Int.cast_sub]
    rcases hw with h|h <;> simp [h]
  have hb := condExp_congr_ae (m:=F n) ha
  rwa [condExp_const (F.le n) (1:ℝ)] at hb

end ProSto.Martingales
