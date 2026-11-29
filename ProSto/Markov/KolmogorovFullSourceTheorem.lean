import ProSto.Markov.KolmogorovSourceWeightCriterion
import ProSto.Markov.SourceMarkovProcessCharacterization

/-!
# Full source Kolmogorov reversibility theorem for actual measures

Source: `ch-markov.tex:3080ff`. The chapter's measures are nonzero with
finite singleton masses. The constructed weight defines an actual measure
on the original countable space. Both the literal cycle criterion and
uniqueness up to a positive scalar are asserted for these actual measures.
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

def sourceReversibleWeightMeasure (μ : E → ℝ≥0∞) : Measure E :=
  Measure.sum (fun x => μ x • Measure.dirac x)

def SourceReversibleMeasure (K : E → E → ℝ≥0∞) (μ : Measure E) : Prop :=
  (∀ x, μ {x} ≠ ⊤) ∧ μ ≠ 0 ∧ SourceDetailedBalance (fun x => μ {x}) K

omit [Countable E] [DecidableEq E] in
theorem sourceReversibleWeightMeasure_singleton (μ : E → ℝ≥0∞) (x : E) :
    sourceReversibleWeightMeasure μ {x} = μ x := by
  rw [sourceReversibleWeightMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

omit [MeasurableSingletonClass E] [DecidableEq E] in
theorem sourceReversibleMeasure_iff_weight (K : E → E → ℝ≥0∞) (μ : Measure E) :
    SourceReversibleMeasure K μ ↔ SourceReversibleWeight K (fun x => μ {x}) := by
  constructor
  · rintro ⟨hf, hn, hd⟩
    refine ⟨hf, ?_, hd⟩
    by_contra! h
    apply hn
    apply Measure.ext_of_singleton
    intro x
    exact le_antisymm (h x) bot_le
  · rintro ⟨hf, ⟨x,hx⟩,hd⟩
    refine ⟨hf, ?_, hd⟩
    intro hzero
    have hh := hx.ne'
    apply hh
    rw [hzero]
    simp

omit [DecidableEq E] in
theorem sourceReversibleWeight_actualMeasure (K : E → E → ℝ≥0∞)
    (μ : E → ℝ≥0∞) (hμ : SourceReversibleWeight K μ) :
    SourceReversibleMeasure K (sourceReversibleWeightMeasure μ) := by
  rw [sourceReversibleMeasure_iff_weight]
  simpa only [sourceReversibleWeightMeasure_singleton] using hμ

/-- The exact original criterion and proportionality for actual source
measures, with no finite-total-mass or invariant-probability assumption. -/
theorem kolmogorov_full_source_theorem (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hirr : SourceCycleIrreducible K)
    (hsym : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    ((∃ μ : Measure E, SourceReversibleMeasure K μ) ↔ SourceKernelCycleIdentity K) ∧
    (∀ μ ν : Measure E, SourceReversibleMeasure K μ → SourceReversibleMeasure K ν →
      ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ μ = c • ν) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨μ,hμ⟩
    exact sourceKernelCycles_of_reversibleWeight K hrow hirr (fun x => μ {x})
      ((sourceReversibleMeasure_iff_weight K μ).mp hμ)
  · intro hc
    obtain ⟨μ,hμ⟩ := sourceReversibleWeight_of_kernelCycles K hrow hirr hsym hc
    exact ⟨sourceReversibleWeightMeasure μ, sourceReversibleWeight_actualMeasure K μ hμ⟩
  · intro μ ν hμ hν
    obtain ⟨c,hc,hfin,he⟩ := sourceReversibleWeights_proportional K hrow hirr hsym
      (fun x => μ {x}) (fun x => ν {x})
      ((sourceReversibleMeasure_iff_weight K μ).mp hμ)
      ((sourceReversibleMeasure_iff_weight K ν).mp hν)
    refine ⟨c,hc,hfin,?_⟩
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.smul_apply, smul_eq_mul]
    exact he x

omit [MeasurableSingletonClass E] [Countable E] in
/-- A genuine original chain supplies the nonempty state space implicit in
one-class irreducibility; empty-state vacuity is not used to create a measure. -/
theorem sourceMarkovProcess_cycleIrreducible {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω E)
    (hirr : ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower S.transition n x y) :
    SourceCycleIrreducible S.transition := by
  refine ⟨?_, hirr⟩
  by_contra h
  let : IsEmpty E := not_nonempty_iff.mp h
  have hh := S.initialLaw_sum
  simp at hh

end ProSto.Markov
