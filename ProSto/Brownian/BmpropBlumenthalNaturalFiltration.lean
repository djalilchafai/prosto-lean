import ProSto.Brownian.BmpropBlumenthalMultiTimeDCT
import ProSto.Brownian.BmpropShiftedVectorPastIndependence
import ProSto.Brownian.BmpropSmallTimeSupAssembly

/-!
# The multi-time Blumenthal step for the natural Brownian filtration

Source: `ch-brownien.tex`, proof of `bmprop` (i), lines 615–629. This module
removes the event/vector independence interface from the DCT lemma by taking
the course's natural filtration `Fₜ = σ(Bₛ : s ≤ t)`. Mathlib identifies its
time-`t` sigma-algebra with the comap of the Brownian path restricted to
`Set.Iic t`; the shifted-vector independence theorem then supplies the exact
independence required by the DCT step.

The filtration is a sub-sigma-algebra of the ambient space when each evaluation
`B t` is measurable, which is exposed as the adaptation premise here. This
module does not prove the result for an arbitrary larger filtration, nor does
it extend finite-dimensional test functions by the monotone-class theorem or
derive Blumenthal's zero-one conclusion.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProSto.Brownian

/-- The finite-dimensional test identity from the course's lines 615–629,
with the filtration set to the natural filtration of `B`. In particular,
the event/vector independence premise is derived rather than assumed. -/
theorem bmprop_multiTime_test_integral_factorization_natural
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    {k : ℕ} (times : Fin k → ℝ≥0)
    (ε : ℕ → ℝ≥0)
    (hεTendsto : Filter.Tendsto (fun n => (ε n : ℝ)) Filter.atTop (𝓝 0))
    (hεPos : ∀ n, 0 < ε n)
    (hεLess : ∀ n i, ε n < times i)
    (A : Set Ω)
    (hA : MeasurableSet[
      bmpropF0plus (MeasureTheory.Filtration.natural B
        (fun t => (hadapt t).stronglyMeasurable))] A)
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hfBound : ∀ x, ‖f x‖ ≤ C) :
    ∫ ω in A, f (fun i => B (times i) ω) ∂P =
      (P A).toReal * ∫ ω, f (fun i => B (times i) ω) ∂P := by
  let hStrong : ∀ t, StronglyMeasurable (B t) := fun t =>
    (hadapt t).stronglyMeasurable
  let F : MeasureTheory.Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    MeasureTheory.Filtration.natural B hStrong
  have hAambient : MeasurableSet A :=
    bmpropF0plus_le_ambient F A hA
  have hAall : MeasurableSet[bmpropF0plusAll F] A := by
    rw [← bmpropF0plus_eq_all F]
    exact hA
  have hAcomap (n : ℕ) (hn : 0 < ε n) :
      MeasurableSet[
        MeasurableSpace.comap (brownianPastPath (B := B) (ε n)) inferInstance] A := by
    have hAt : MeasurableSet[F (ε n)] A :=
      (MeasurableSpace.measurableSet_iInf.mp hAall) ⟨ε n, hn⟩
    have hAtNatural :
        MeasurableSet[(MeasureTheory.Filtration.natural B hStrong) (ε n)] A := by
      simpa [F] using hAt
    rw [MeasureTheory.Filtration.natural_eq_comap B hStrong (ε n)] at hAtNatural
    exact hAtNatural
  have hIndependent (n : ℕ) (hn : 0 < ε n)
      (hni : ∀ i, ε n < times i) :
      (A.indicator (fun _ : Ω => (1 : ℝ))) ⟂ᵢ[P]
        (fun ω i => B (times i) ω - B (ε n) ω) :=
    brownian_shiftedVector_indep_pastEvent hB (ε n) times hni A (hAcomap n hn)
  exact bmprop_multiTime_test_integral_factorization_of_shifted_independence
    hB times ε hεTendsto hεPos hεLess A hAambient f hf C hC hfBound hIndependent

end ProSto.Brownian
