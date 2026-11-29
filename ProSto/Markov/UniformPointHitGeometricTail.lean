import ProSto.Markov.AbsorptionMeanHittingRecurrenceBridge
import ProSto.Markov.DirichletSourceFirstStepLaw
import ProSto.Markov.AbsorptionSourceFirstHit

/-! The source geometric coupling proof: a uniform one-step probability of
hitting one fixed point yields a geometric bound for the actual hitting tail. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem uniformPointHit_survival_recurrence_bound (K : E → E → ℝ≥0∞)
    (hK : ∀ x,∑' y,K x y=1) (z : E) (δ : ℝ≥0∞)
    (hδ : ∀ x,δ≤K x z) (n : ℕ) (x : E) :
    1-finiteHittingRecurrence K {z} n x≤(1-δ)^n := by
  induction n generalizing x with
  | zero => simp only [pow_zero]; exact tsub_le_self
  | succ n ih =>
    by_cases hx : x∈({z} : Set E)
    · rw [finiteHittingRecurrence_onTarget K {z} (n+1) x hx,tsub_self]
      exact bot_le
    · rw [meanHittingSurvival_step K hK {z} n x hx]
      calc
        (∑' y,K x y*(1-finiteHittingRecurrence K {z} n y))≤
            ∑' y,K x y*((1-(if y=z then 1 else 0 : ℝ≥0∞))*(1-δ)^n) := by
          apply ENNReal.tsum_le_tsum
          intro y
          apply mul_le_mul' le_rfl
          by_cases hy : y=z
          · subst y
            simp [finiteHittingRecurrence_onTarget K {z} n z (by simp)]
          · simpa [hy] using ih y
        _ = (∑' y,K x y*(1-(if y=z then 1 else 0 : ℝ≥0∞)))*(1-δ)^n := by
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro y
          exact (mul_assoc _ _ _).symm
        _ = (1-K x z)*(1-δ)^n := by
          rw [transitionRow_tsum_complement K hK x (fun y => if y=z then 1 else 0)
            (fun y => by split <;> simp)]
          simp [mul_ite]
        _ ≤ (1-δ)*(1-δ)^n := mul_le_mul' (tsub_le_tsub_left (hδ x) 1) le_rfl
        _ = (1-δ)^(n+1) := by rw [pow_succ]; ac_rfl

theorem uniformPointHit_canonical_tail_bound (K : E → E → ℝ≥0∞)
    (hK : ∀ x,∑' y,K x y=1) (z : E) (δ : ℝ≥0∞)
    (hδ : ∀ x,δ≤K x z) (n : ℕ) (x : E) :
    (canonicalSourceLawFrom K hK x).measure {ω | (n : WithTop ℕ)<sourcePathFirstHit {z} ω}≤(1-δ)^n := by
  have he : {ω : ℕ → E | (n : WithTop ℕ)<sourcePathFirstHit {z} ω}=pathAvoidSet n {z} := by
    ext ω
    change ((n : WithTop ℕ)<sourcePathFirstHit {z} ω) ↔ _
    rw [sourcePathFirstHit_survival]
    rfl
  rw [he,sourceDirichlet_canonical_eq_IT,
    homogeneousMarkovPathMeasure_avoid_eq_one_sub_hittingRecurrence K hK {z}
      (measurableSet_singleton z) x n]
  exact uniformPointHit_survival_recurrence_bound K hK z δ hδ n x

end ProSto.Markov
