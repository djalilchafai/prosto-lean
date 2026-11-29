import ProSto.Poisson.PpsFirstHitTime
import ProSto.Poisson.PoissonDyadicUpperApproximation
import ProSto.Poisson.PoissonStoppingDyadicCells

/-! Source `pps-carac` (ii) ⇒ (i): a globally measurable version of the
actual infimum hitting times. Countable dyadic observations give the same
infimum on every monotone right-continuous path, with infinity for an
unreached level. No hitting-time law is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

def ppsSourceLevelTime (p : ℝ≥0 → ℕ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ k : ℕ, if j ≤ p (poissonDyadicTime n k) then
    (poissonDyadicTime n k : ℝ≥0∞) else ∞

theorem ppsSourceLevelTime_measurable (j : ℕ) :
    Measurable (fun p : ℝ≥0 → ℕ => ppsSourceLevelTime p j) := by
  classical
  apply Measurable.iInf
  intro n
  apply Measurable.iInf
  intro k
  exact measurable_const.ite (measurableSet_le measurable_const (measurable_pi_apply _)) measurable_const

theorem ppsSourceLevelTime_zero (p : ℝ≥0 → ℕ) : ppsSourceLevelTime p 0 = 0 := by
  apply le_antisymm _ bot_le
  apply iInf_le_of_le 0
  apply iInf_le_of_le 0
  simp [poissonDyadicTime]

theorem ppsSourceLevelTime_eq_firstHit (p : ℝ≥0 → ℕ) (j : ℕ)
    (hm : Monotone p) (hc : ∀ t, ContinuousWithinAt p (Ici t) t) :
    ppsSourceLevelTime p j = PpsFirstHitTime.firstHitTime p j := by
  classical
  let τ : ℝ≥0∞ := PpsFirstHitTime.firstHitTime p j
  have hiff (t : ℝ≥0) : τ ≤ (t : ℝ≥0∞) ↔ j ≤ p t :=
    PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous p j hm hc t
  apply le_antisymm
  · change ppsSourceLevelTime p j ≤ τ
    by_cases hτ : τ = ∞
    · simpa only [hτ] using (le_top : ppsSourceLevelTime p j ≤ (∞ : ℝ≥0∞))
    let a := τ.toNNReal
    have ha : (a : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτ
    have hbound (n : ℕ) : ppsSourceLevelTime p j ≤ (poissonDyadicUpper n a : ℝ≥0∞) := by
      let k := Nat.floor (a * (2 : ℝ≥0)^n)+1
      have he : poissonDyadicTime n k = poissonDyadicUpper n a := rfl
      have hj : j ≤ p (poissonDyadicUpper n a) := (hiff _).mp (by
        rw [← ha]
        exact ENNReal.coe_le_coe.mpr (poissonDyadicUpper_gt n a).le)
      apply iInf_le_of_le n
      apply iInf_le_of_le k
      rw [he, ite_eq_left hj]
    have ht : Tendsto (fun n => (poissonDyadicUpper n a : ℝ≥0∞)) atTop (𝓝 τ) := by
      rw [← ha]
      exact (ENNReal.continuous_coe.tendsto a).comp (poissonDyadicUpper_tendsto a)
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hbound)
  · change τ ≤ ppsSourceLevelTime p j
    apply le_iInf
    intro n
    apply le_iInf
    intro k
    by_cases hj : j ≤ p (poissonDyadicTime n k)
    · rw [ite_eq_left hj]
      exact (hiff _).mpr hj
    · rw [ite_eq_right hj]
      exact le_top

theorem ppsSourceLevelTime_le_iff (p : ℝ≥0 → ℕ) (j : ℕ)
    (hm : Monotone p) (hc : ∀ t, ContinuousWithinAt p (Ici t) t) (t : ℝ≥0) :
    ppsSourceLevelTime p j ≤ (t : ℝ≥0∞) ↔ j ≤ p t := by
  rw [ppsSourceLevelTime_eq_firstHit p j hm hc]
  exact PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous p j hm hc t

end ProSto.Poisson
