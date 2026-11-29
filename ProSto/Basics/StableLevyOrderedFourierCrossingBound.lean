import ProSto.Basics.StableLevyCountableFourierObservations
import ProSto.Basics.StableLevyCountableCompactGrids
import ProSto.Basics.StableLevyUpcrossingWitness

/-! Every chronologically ordered Fourier crossing witness is retained
by some actual compact grid and counted by its proved upcrossing bound. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_ordered_fourier_crossing_witness_le_grid_bound (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T : ℝ≥0)
    (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (hab : a < b) (K : ℕ)
    (hK : ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
      (stableLevyCountableCompactGrid u T n) L a b z ≤ K)
    (m : ℕ) (l r : ℕ → ℕ)
    (hlr : ∀ j, j < m → u (l j) < u (r j)) (hrT : ∀ j, j < m → u (r j) ≤ T)
    (horder : ∀ i j, i < j → j < m → u (r i) < u (l j))
    (hlo : ∀ j, j < m → L (stableLevyCountableFourierObservation α p θ u z (l j)) ≤ a)
    (hhi : ∀ j, j < m → b ≤ L (stableLevyCountableFourierObservation α p θ u z (r j))) : m ≤ K := by
  let S := (Finset.range m).image l ∪ (Finset.range m).image r
  let n := S.sup id+1
  let I := stableLevyCountableCompactGrid u T n
  have hIl (j : ℕ) (hj : j < m) : l j ∈ I := by
    apply stableLevyCountableCompactGrid_contains u T _ _ ((hlr j hj).le.trans (hrT j hj))
    apply Nat.lt_succ_of_le
    exact Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩))
  have hIr (j : ℕ) (hj : j < m) : r j ∈ I := by
    apply stableLevyCountableCompactGrid_contains u T _ _ (hrT j hj)
    apply Nat.lt_succ_of_le
    exact Finset.le_sup (f := id) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩))
  let lp : ℕ → ℕ := fun j => if hj : j < m then (stableLevyObservationPosition I u ⟨l j,hIl j hj⟩).val else 0
  let rp : ℕ → ℕ := fun j => if hj : j < m then (stableLevyObservationPosition I u ⟨r j,hIr j hj⟩).val else 0
  have hw : m ≤ stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z := by
    apply stableLevy_upcrossing_witness_le_count
      (fun i z => L (stableLevyCountableGridFourier α p θ u hu0 I z i)) z a b hab
      (stableLevyObservationCount I u+1) m lp rp
    · intro j hj
      dsimp only [lp,rp]
      rw [dite_eq_left hj,dite_eq_left hj]
      exact (stableLevyObservationPosition_strictMono_time u I _ _ (hlr j hj)).le
    · intro j hj
      dsimp only [rp]
      rw [dite_eq_left hj]
      exact (stableLevyObservationPosition I u ⟨r j,hIr j hj⟩).isLt
    · intro j hj
      dsimp only [lp,rp]
      rw [dite_eq_left (Nat.lt_of_succ_lt hj),dite_eq_left hj]
      exact (stableLevyObservationPosition_strictMono_time u I _ _
        (horder j (j+1) (Nat.lt_succ_self j) hj)).le
    · intro j hj
      change L (stableLevyCountableGridFourier α p θ u hu0 I z (lp j)) ≤ a
      dsimp only [lp]
      rw [dite_eq_left hj,stableLevyCountableGridFourier_position]
      exact hlo j hj
    · intro j hj
      change b ≤ L (stableLevyCountableGridFourier α p θ u hu0 I z (rp j))
      dsimp only [rp]
      rw [dite_eq_left hj,stableLevyCountableGridFourier_position]
      exact hhi j hj
  exact hw.trans (hK n)

end ProSto.Basics
