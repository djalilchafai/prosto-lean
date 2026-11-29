import ProSto.Basics.StableLevyJ1SupportedClockDistance

/-! Marks outside the horizon may be removed even when they are nonzero.
Combining this exact path identity with supported-clock alignment controls
actual finite jump arrays using only their active interior jumps. -/
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1RealFiniteJumpPath_remove_inactive (k : ℕ) (u z : Fin k → ℝ)
    (A : Finset (Fin k)) (hinactive : ∀ i,i ∉ A → z i = 0 ∨ 1 < u i) :
    stableLevyJ1RealFiniteJumpPath u z =
      stableLevyJ1RealFiniteJumpPath u (fun i => if i ∈ A then z i else 0) := by
  classical
  apply StableLevyJ1Path.ext
  funext t
  simp_rw [stableLevyJ1RealFiniteJumpPath_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hA : i ∈ A
  · simp only [ite_eq_left hA]
  · rw [ite_eq_right hA]
    rcases hinactive i hA with hz | hu
    · simp [hz]
    · have ht : ¬u i ≤ (t : ℝ) := fun hh => (not_lt.mpr (hh.trans t.property.2)) hu
      simp [ht]

theorem stableLevyJ1_active_horizon_clock_distance (k : ℕ) (u v z : Fin k → ℝ)
    (A : Finset (Fin k)) (hu : StrictMono u) (hv : StrictMono v)
    (hui : ∀ i,i ∈ A → 0 < u i ∧ u i < 1) (hvi : ∀ i,i ∈ A → 0 < v i ∧ v i < 1)
    (hinactiveU : ∀ i,i ∉ A → z i = 0 ∨ 1 < u i)
    (hinactiveV : ∀ i,i ∉ A → z i = 0 ∨ 1 < v i)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : ∀ i,i ∈ A → |u i-v i| ≤ δ) (c : ℝ) :
    dist (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath v z))
      (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath u z)) ≤
        (1+|c|)*(3 : ℝ)^A.card*(A.card : ℝ)*δ := by
  classical
  rw [stableLevyJ1RealFiniteJumpPath_remove_inactive k u z A hinactiveU,
    stableLevyJ1RealFiniteJumpPath_remove_inactive k v z A hinactiveV]
  exact stableLevyJ1_supported_clock_distance k u v (fun i => if i ∈ A then z i else 0) A
    (fun i hi => ite_eq_right hi) hu hv hui hvi δ hδ hclose c

end ProSto.Basics
