import ProSto.Basics.StableLevyCountableGridFourierRefinement
import ProSto.Basics.StableLevyUpcrossingRefinement

/-! Actual finite-grid Fourier crossing counts form an increasing family
under inclusion of observation sets, pointwise on the original countable
process sample space. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCountableGridFourier (α p θ : ℝ) (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (z : ℕ → ℝ) : ℕ → ℂ :=
  stableLevyFiniteGridFourierPath α p θ (stableLevyObservationSchedule I u)
    (fun j => z (stableLevyCountableObservationSelector u hu0 I j))

def stableLevyCountableGridUpcrossings (α p θ : ℝ) (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (z : ℕ → ℝ) : ℕ :=
  upcrossingsBefore a b (fun n z => L (stableLevyCountableGridFourier α p θ u hu0 I z n))
    (stableLevyObservationCount I u+1) z

theorem stableLevyCountableGridUpcrossings_mono (α p θ : ℝ) (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I J : Finset ℕ) (hJI : J ⊆ I) (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (hab : a < b)
    (z : ℕ → ℝ) :
    stableLevyCountableGridUpcrossings α p θ u hu0 J L a b z ≤
      stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z := by
  let φ : ℕ → ℕ := fun j => if h : j < stableLevyObservationCount J u+1 then
    (stableLevyObservationRefinement I J hJI u ⟨j,h⟩).val else 0
  apply stableLevy_upcrossing_refinement _ _ z z a b hab
    (stableLevyObservationCount J u+1) (stableLevyObservationCount I u+1) φ
  · intro i hi j hj hij
    change i < stableLevyObservationCount J u+1 at hi
    change j < stableLevyObservationCount J u+1 at hj
    have hh := stableLevyObservationRefinement_mono I J hJI u
      (show (⟨i,hi⟩ : Fin (stableLevyObservationCount J u+1)) ≤ ⟨j,hj⟩ from hij)
    dsimp only [φ]
    rw [dite_eq_left hi,dite_eq_left hj]
    exact hh
  · intro i hi
    simpa only [φ,dite_eq_left hi] using (stableLevyObservationRefinement I J hJI u ⟨i,hi⟩).isLt
  · intro i hi
    change L (stableLevyCountableGridFourier α p θ u hu0 J z i) =
      L (stableLevyCountableGridFourier α p θ u hu0 I z (φ i))
    dsimp only [φ]
    rw [dite_eq_left hi]
    exact congrArg L (stableLevyCountableGridFourier_refinement α p θ u hu0 I J hJI z ⟨i,hi⟩)

end ProSto.Basics
