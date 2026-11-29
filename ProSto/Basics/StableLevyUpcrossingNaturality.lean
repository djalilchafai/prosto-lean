import Mathlib.Probability.Martingale.Upcrossing

/-! Crossing counts depend only on the actual scalar trajectory at the
sample, allowing proved path-law transport without filtration changes. -/
open MeasureTheory Set Filter
noncomputable section
namespace ProSto.Basics

theorem stableLevy_upper_crossing_pullback {A B : Type*} (f : ℕ → A → ℝ)
    (T : B → A) (a b : ℝ) (N m : ℕ) (ω : B) :
    upperCrossingTime a b (fun n ω => f n (T ω)) N m ω =
      upperCrossingTime a b f N m (T ω) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [upperCrossingTime_succ,upperCrossingTime_succ,ih]
    rfl

theorem stableLevy_upcrossings_pullback {A B : Type*} (f : ℕ → A → ℝ)
    (T : B → A) (a b : ℝ) (N : ℕ) (ω : B) :
    upcrossingsBefore a b (fun n ω => f n (T ω)) N ω =
      upcrossingsBefore a b f N (T ω) := by
  unfold upcrossingsBefore
  congr 1
  ext m
  change upperCrossingTime a b (fun n ω => f n (T ω)) N m ω < N ↔
    upperCrossingTime a b f N m (T ω) < N
  rw [stableLevy_upper_crossing_pullback]

end ProSto.Basics
