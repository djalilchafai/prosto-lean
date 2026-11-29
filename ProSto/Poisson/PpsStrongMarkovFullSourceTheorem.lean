import ProSto.Poisson.SourcePoissonGoodClockModel
import ProSto.Poisson.SourcePoissonStrongConditionalLaws
import ProSto.Poisson.SourcePoissonStoppedResidualPath
import ProSto.Poisson.SourcePoissonCountRightContinuity
import ProSto.Poisson.PoissonDyadicUpperMonotonicity

/-!
# Full source strong Markov theorem for the simple Poisson process

`ch-poisson.tex:strong:markov:pp`, 599–727. Original measurable iid
exponential waits and an arbitrary possibly infinite stopping time for the
exact natural filtration imply all literal law and independence assertions.

The proof uses the printed strict dyadic upper approximation, countable-grid
weak Markov factorization, right continuity, indicator dominated convergence
at finite coordinates, and whole-path cylinder uniqueness. Measurability of
N_T uses the printed bounded clipped approximation. The ambient stopping
sigma-algebra is the literal source definition; finite-event transfer to
Mathlib's terminal-field convention is derived separately.

No AE-finiteness premise is imposed. Every raw finite/past/count identity
includes null events. Normalized probability assertions require only that
their displayed conditioning event is nonnull. Values at T=∞ are explicitly
zero and do not enter the finite-event assertions. The actual shifted paths
also retain a simultaneous positive nonexplosive residual-clock representation.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem pps_strong_markov_full_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
      (sourcePoissonStoppedCount E T) ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      (P.restrict (A ∩ {ω | T ω < ∞})).map (sourcePoissonStoppedShift E T) =
        P (A ∩ {ω | T ω < ∞}) • sourcePoissonProcessLaw rate) ∧
    (P {ω | T ω < ∞} ≠ 0 →
      HasLaw (sourcePoissonStoppedShift E T) (sourcePoissonProcessLaw rate)
        (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonStoppedShift E T) inferInstance)
        (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
        (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
      IndepFun (sourcePoissonStoppedShift E T) (sourcePoissonStoppedCount E T)
        (ProbabilityTheory.cond P {ω | T ω < ∞})) ∧
    (∀ (m : ℕ) (A : Set Ω),
      MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A →
      (P.restrict (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m})).map
        (sourcePoissonStoppedFuture E T) =
          P (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) • sourcePoissonStartedLaw rate m) ∧
    (∀ m : ℕ, P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m} ≠ 0 →
      HasLaw (sourcePoissonStoppedFuture E T) (sourcePoissonStartedLaw rate m)
        (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonStoppedFuture E T) inferInstance)
        (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
        (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m})) ∧
    (∀ᵐ ω ∂P, T ω < ∞ →
      (∀ i, 0 < sourcePoissonStoppedResidual E T ω i) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n) ∧
      sourcePoissonStoppedShift E T ω = sourcePoissonPath (sourcePoissonStoppedResidual E T ω)) ∧
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ContinuousWithinAt (sourcePoissonIidPath E ω) (Ici s) s) := by
  exact ⟨sourcePoissonStoppedCount_stopping_measurable E hE T hT,
    sourcePoisson_stopped_shift_restricted_law P E hE rate hr hlaw hind T hT,
    sourcePoisson_stopped_shift_conditioned_law_independence P E hE rate hr hlaw hind T hT,
    sourcePoisson_stopped_future_restricted_law P E hE rate hr hlaw hind T hT,
    sourcePoisson_stopped_future_conditioned_law_independence P E hE rate hr hlaw hind T hT,
    sourcePoisson_stopped_residual_path_ae P E rate hr hlaw hind T,
    sourcePoisson_iid_rightContinuous_ae P E rate hr hlaw hind⟩

end ProSto.Poisson
