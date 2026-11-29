import ProSto.Basics.StableLevyUpcrossingWitness

/-! Actual upcrossing counts cannot decrease under an order-preserving
refinement retaining every observed value. No regularity assumption is used. -/
open MeasureTheory Set Filter
noncomputable section
namespace ProSto.Basics

theorem stableLevy_upcrossing_refinement {A B : Type*} (f : ℕ → A → ℝ) (g : ℕ → B → ℝ)
    (x : A) (y : B) (a b : ℝ) (hab : a < b) (N M : ℕ) (φ : ℕ → ℕ)
    (hmono : MonotoneOn φ (Iio N)) (hbound : ∀ i, i < N → φ i < M)
    (he : ∀ i, i < N → f i x = g (φ i) y) :
    upcrossingsBefore a b f N x ≤ upcrossingsBefore a b g M y := by
  by_cases hN : N = 0
  · subst N
    simp only [upcrossingsBefore_zero]
    exact Nat.zero_le _
  have hNpos := Nat.pos_of_ne_zero hN
  let m := upcrossingsBefore a b f N x
  let l : ℕ → ℕ := fun j => lowerCrossingTime a b f N j x
  let r : ℕ → ℕ := fun j => upperCrossingTime a b f N (j+1) x
  have hr (j : ℕ) (hj : j < m) : r j < N :=
    upperCrossingTime_lt_of_le_upcrossingsBefore hNpos hab (Nat.succ_le_iff.mpr hj)
  have hl (j : ℕ) (hj : j < m) : l j < N :=
    lowerCrossingTime_le_upperCrossingTime_succ.trans_lt (hr j hj)
  apply stableLevy_upcrossing_witness_le_count g y a b hab M m (fun j => φ (l j)) (fun j => φ (r j))
  · intro j hj
    exact hmono (hl j hj) (hr j hj) lowerCrossingTime_le_upperCrossingTime_succ
  · intro j hj
    exact hbound _ (hr j hj)
  · intro j hj
    exact hmono (hr j (Nat.lt_of_succ_lt hj)) (hl (j+1) hj) upperCrossingTime_le_lowerCrossingTime
  · intro j hj
    rw [← he _ (hl j hj)]
    exact stoppedValue_lowerCrossingTime (hl j hj).ne
  · intro j hj
    rw [← he _ (hr j hj)]
    exact stoppedValue_upperCrossingTime (hr j hj).ne

end ProSto.Basics
