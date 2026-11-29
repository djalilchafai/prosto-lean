import ProSto.Basics.StableLevyCountableGridUpcrossingMonotonicity

/-! Actual canonical Fourier observations at each countable time and
exact agreement with every finite grid retaining that time. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCountableCoordinateRepresentative (u : ℕ → ℝ≥0) (i : ℕ) : ℕ :=
  stableLevyCountableTimeRepresentative u ⟨u i,⟨i,rfl⟩⟩

def stableLevyCountableFourierObservation (α p θ : ℝ) (u : ℕ → ℝ≥0)
    (z : ℕ → ℝ) (i : ℕ) : ℂ :=
  Complex.exp (-((u i : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*
    Complex.exp (((θ*z (stableLevyCountableCoordinateRepresentative u i) : ℝ) : ℂ)*Complex.I)

theorem stableLevyCountableObservationSelector_position (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (i : I) :
    stableLevyCountableObservationSelector u hu0 I (stableLevyObservationPosition I u i) =
      stableLevyCountableCoordinateRepresentative u i.val := by
  unfold stableLevyCountableObservationSelector stableLevyCountableCoordinateRepresentative
  apply congrArg (stableLevyCountableTimeRepresentative u)
  apply Subtype.ext
  exact stableLevyObservationPosition_time I u i

theorem stableLevyCountableGridFourier_position (α p θ : ℝ) (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (z : ℕ → ℝ) (i : I) :
    stableLevyCountableGridFourier α p θ u hu0 I z (stableLevyObservationPosition I u i).val =
      stableLevyCountableFourierObservation α p θ u z i.val := by
  unfold stableLevyCountableGridFourier
  rw [stableLevyFiniteGridFourierPath_at,stableLevyObservationPosition_time,
    stableLevyObservationSchedule_zero,stableLevyCountableObservationSelector_position]
  simp only [NNReal.coe_zero,sub_zero]
  rfl

theorem stableLevyObservationPosition_strictMono_time (u : ℕ → ℝ≥0)
    (I : Finset ℕ) (i j : I) (hij : u i.val < u j.val) :
    stableLevyObservationPosition I u i < stableLevyObservationPosition I u j := by
  exact (stableLevyObservationOrder I u).symm.strictMono hij

end ProSto.Basics
