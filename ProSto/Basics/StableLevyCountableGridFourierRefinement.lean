import ProSto.Basics.StableLevyFiniteGridFourierPathLaw
import ProSto.Basics.StableLevyCountableObservationSelectors

/-! Exact pointwise compatibility of the actual Fourier observations
under nested grids; no identification of raw filtrations is used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteGridFourierPath_at {k : ℕ} (α p θ : ℝ)
    (u : Fin (k+1) → ℝ≥0) (z : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    stableLevyFiniteGridFourierPath α p θ u z j.val =
      Complex.exp (-(((u j : ℝ)-(u 0 : ℝ) : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*
        Complex.exp (((θ*z j : ℝ) : ℂ)*Complex.I) := by
  unfold stableLevyFiniteGridFourierPath
  simp only [min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem stableLevyCountableGridFourier_refinement (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (I J : Finset ℕ) (hJI : J ⊆ I)
    (z : ℕ → ℝ) (j : Fin (stableLevyObservationCount J u+1)) :
    stableLevyFiniteGridFourierPath α p θ (stableLevyObservationSchedule J u)
      (fun i => z (stableLevyCountableObservationSelector u hu0 J i)) j.val =
    stableLevyFiniteGridFourierPath α p θ (stableLevyObservationSchedule I u)
      (fun i => z (stableLevyCountableObservationSelector u hu0 I i))
      (stableLevyObservationRefinement I J hJI u j).val := by
  rw [stableLevyFiniteGridFourierPath_at,stableLevyFiniteGridFourierPath_at,
    stableLevyObservationRefinement_time,stableLevyObservationSchedule_zero,
    stableLevyObservationSchedule_zero,stableLevyCountableObservationSelector_refinement]

end ProSto.Basics
