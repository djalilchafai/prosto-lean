import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The chapter convention for countable state spaces, `ch-markov.tex`
lines 62–74 (remark "Convention pour ce chapitre"). -/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Markov

/-- Lines 63–64: on a set carrying the discrete topology, the Borel σ-algebra
is the σ-algebra of all subsets, and every subset is open; for a countable
set, measurable singletons already force every subset to be measurable. -/
theorem source_countable_state_discrete_tribe {E : Type*} :
    (∀ [TopologicalSpace E] [DiscreteTopology E],
        borel E = ⊤ ∧ ∀ A : Set E, IsOpen A) ∧
      (∀ [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E],
        ∀ A : Set E, MeasurableSet A) := by
  refine ⟨fun {_ _} => ⟨borel_eq_top_of_discrete, fun A => isOpen_discrete A⟩, ?_⟩
  intro _ _ _ A
  exact A.to_countable.measurableSet

/-- Lines 64–65: every real function on a discrete space is continuous
(and hence measurable for the Borel = discrete σ-algebra). -/
theorem source_discrete_real_function_continuous {E : Type*}
    [TopologicalSpace E] [DiscreteTopology E] (f : E → ℝ) : Continuous f :=
  continuous_of_discreteTopology

/-- Lines 65–66: a measure on a countable discrete space is the sum of its
atoms, `μ(A) = ∑_{x ∈ A} μ(x)`, for every subset `A`. -/
theorem source_countable_measure_atomic_sum {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] (μ : Measure E) (A : Set E) :
    μ A = ∑' x : A, μ {(x : E)} := by
  rw [← Measure.tsum_indicator_apply_singleton μ A A.to_countable.measurableSet,
    tsum_subtype A (fun x => μ {x})]

/-- Lines 67–69: for a measure finite on singletons (chapter convention,
lines 70–73), `f` is `μ`-integrable iff `∑ |f(x)| μ(x)` converges, and then
the integral is the weighted series `∑ f(x) μ(x)`. -/
theorem source_countable_integrable_iff_and_integral {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] (μ : Measure E)
    (hfin : ∀ x, μ {x} ≠ ∞) (f : E → ℝ) :
    (Integrable f μ ↔ Summable (fun x => |f x| * μ.real {x})) ∧
      (Integrable f μ → ∫ x, f x ∂μ = ∑' x, f x * μ.real {x}) := by
  have hμ : Measure.sum (fun x => μ {x} • Measure.dirac x) = μ := μ.sum_smul_dirac
  refine ⟨?_, ?_⟩
  · rw [← hμ, integrable_sum_dirac_iff hfin]
    rw [hμ]
    constructor
    · intro h
      refine h.congr fun x => ?_
      simp [measureReal_def, Real.norm_eq_abs, mul_comm]
    · intro h
      refine h.congr fun x => ?_
      simp [measureReal_def, Real.norm_eq_abs, mul_comm]
  · intro hf
    rw [integral_countable hf]
    exact tsum_congr fun x => by simp [smul_eq_mul, mul_comm]

/-- Lines 69–70: a measure `μ` on `E` charges the state `x` when `μ(x) > 0`. -/
def SourceCharges {E : Type*} [MeasurableSpace E] (μ : Measure E) (x : E) : Prop :=
  0 < μ {x}

theorem source_charges_iff {E : Type*} [MeasurableSpace E] (μ : Measure E) (x : E) :
    SourceCharges μ x ↔ μ {x} ≠ 0 := pos_iff_ne_zero

/-- Lines 70–73: a nonzero measure on a countable discrete space charges at
least one state, and a measure finite on every singleton is finite on every
finite set. -/
theorem source_countable_measure_conventions {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] (μ : Measure E) :
    (μ ≠ 0 → ∃ x, SourceCharges μ x) ∧
      ((∀ x, μ {x} ≠ ∞) → ∀ A : Set E, A.Finite → μ A ≠ ∞) := by
  refine ⟨fun h0 => ?_, fun hfin A hA => ?_⟩
  · by_contra h
    push Not at h
    apply h0
    have hz : ∀ x, μ {x} = 0 := fun x => le_antisymm (not_lt.mp (h x)) bot_le
    rw [← μ.sum_smul_dirac]
    simp [hz]
  · rw [source_countable_measure_atomic_sum μ A]
    let _ : Fintype A := hA.fintype
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun x _ => hfin x

end ProSto.Markov
