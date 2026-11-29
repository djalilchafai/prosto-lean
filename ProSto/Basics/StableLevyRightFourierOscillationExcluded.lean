import ProSto.Basics.StableLevyOrderedFourierCrossingBound
import ProSto.Basics.StableLevyRightOscillationWitness

/-! Derived exclusion of right-hand Fourier oscillation at every time
on a path with the actual finite-grid crossing bound. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_right_fourier_oscillation_excluded (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T t B : ℝ≥0)
    (htB : t < B) (hBT : B ≤ T) (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (hab : a < b) (K : ℕ)
    (hK : ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
      (stableLevyCountableCompactGrid u T n) L a b z ≤ K)
    (hlo : ∀ c : ℝ≥0, t < c → c ≤ B → ∃ i, t < u i ∧ u i < c ∧
      L (stableLevyCountableFourierObservation α p θ u z i) ≤ a)
    (hhi : ∀ c : ℝ≥0, t < c → c ≤ B → ∃ i, t < u i ∧ u i < c ∧
      b ≤ L (stableLevyCountableFourierObservation α p θ u z i)) : False := by
  obtain ⟨l,r,hpair,horder⟩ := stableLevy_right_oscillation_crossing_witness u
    (fun i => L (stableLevyCountableFourierObservation α p θ u z i)) t B htB a b hlo hhi (K+1)
  have hk := stableLevy_ordered_fourier_crossing_witness_le_grid_bound α p θ u hu0 z T L a b hab K hK
    (K+1) l r (fun j hj => (hpair j hj).2.1)
    (fun j hj => (hpair j hj).2.2.1.le.trans hBT) horder
    (fun j hj => (hpair j hj).2.2.2.1) (fun j hj => (hpair j hj).2.2.2.2)
  exact Nat.not_succ_le_self K hk

end ProSto.Basics
