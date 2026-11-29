import ProSto.Markov.AbsorptionFullSourceTheorem

/-! `foster`, ch-markov.tex:2097–2131: the killed finite-horizon expectation
bound and its increasing limit. The finite recursion is the source's
nonnegative stopped-potential/telescoping argument in expectation form. The
actual hitting expectation is identified by the already proved source
absorption bridge; no assumed mean-hitting bound is used. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Finite substitutions under a nonnegative strict-drift supersolution. No
zero boundary value of W is required; its nonnegativity on F suffices. -/
theorem foster_finiteMeanHitting_le (K : E → E → ℝ≥0∞) (F : Set E)
    (W : E → ℝ≥0∞) (hW : ∀ x∉F,1+(∑' y,K x y*W y)≤W x) :
    ∀ n x,finiteMeanHittingRecurrence K F n x≤W x := by
  intro n
  induction n with
  | zero => intro x; simp [finiteMeanHittingRecurrence]
  | succ n ih =>
    intro x
    by_cases hx : x∈F
    · rw [finiteMeanHittingRecurrence_onTarget K F (n+1) x hx]
      exact bot_le
    · rw [finiteMeanHittingRecurrence_step K F n x hx]
      apply le_trans _ (hW x hx)
      apply add_le_add le_rfl
      exact ENNReal.tsum_le_tsum fun y =>
        mul_le_mul_of_nonneg_left (ih y) bot_le

/-- The actual zero-entrance expectation is bounded by the source potential. -/
theorem foster_sourceFirstHitMean_le (K : E → E → ℝ≥0∞)
    (hK : ∀ x,∑' y,K x y=1) (F : Set E)
    (W : E → ℝ≥0∞) (hW : ∀ x∉F,1+(∑' y,K x y*W y)≤W x) (x : E) :
    sourceFirstHitMean K hK F x≤W x := by
  rw [sourceFirstHitMean_eq_pathMean,
    ← meanHittingRecurrenceLimit_eq_pathExpectation K hK F (Set.to_countable F).measurableSet x]
  apply iSup_le
  intro n
  exact foster_finiteMeanHitting_le K F W hW n x

end ProSto.Markov
