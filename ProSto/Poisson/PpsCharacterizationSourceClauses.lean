import ProSto.Poisson.SourcePoissonCountingMap
import ProSto.Poisson.PpsCharacterizationShiftedFiniteIncrementLaw
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Exponential

/-! Literal clauses of source `pps-carac` (827–853). Real time is restricted
by 0≤t throughout; no hypothesis is imposed at negative times. Counting is
an actual simultaneous path representation by original iid exponential waits. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def PpsSourceCounting {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ) : Prop :=
  ∃ E : ℕ → Ω → ℝ, (∀ i, Measurable (E i)) ∧
    (∀ i, HasLaw (E i) (expMeasure rate) P) ∧ iIndepFun E P ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → N ω t = sourcePoissonCount (fun i => E i ω) t

def PpsSourcePoissonIncrements {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ) : Prop :=
  PpsIndependentIncrementFamilies P N ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      HasLaw (fun ω => N ω t - N ω s)
        (poissonMeasure (Real.toNNReal (rate*(t-s)))) P

def PpsSourceInfinitesimalBernoulli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ) : Prop :=
  PpsIndependentIncrementFamilies P N ∧
    PpsIncrementFirstOrderBounds P (fun t ε ω => N ω (t+ε) - N ω t) rate

end ProSto.Poisson
