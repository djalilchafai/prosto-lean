import ProSto.Markov.SourceMarkovProcessCharacterization

/-!
# Source chains transfer with their trajectory law

Source: `ch-markov.tex:line-191`, existence/uniqueness and the same-law
assertion immediately following it. The primitive conditional Markov rule is
transported through the measurable trajectory map; it is not assumed for the
new process. The canonical construction from ν,K then yields actual source
process data without a supplied path-law or Markov target contract.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Build the source process directly from a sequence of measurable random
variables and the original primitive conditional Markov rule. Measurability
of the full path is derived coordinatewise, not added as a hypothesis. -/
def sourceMarkovProcess_of_markov_condition
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (μ : Measure Ω) (hprob : IsProbabilityMeasure μ)
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hInitial : ∀ z, μ {ω | X 0 ω = z} = ν z)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X i.val ω = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X i.val ω = a i) ∧ X (n + 1) ω = y} /
          μ {ω | ∀ i : Fin (n + 1), X i.val ω = a i} = K (a (Fin.last n)) y) :
    SourceMarkovProcess Ω E where
  measure := μ
  probability := hprob
  trajectory := fun ω n => X n ω
  measurable_trajectory := measurable_pi_iff.mpr hX
  initialLaw := ν
  initialLaw_sum := hν
  transition := K
  transition_row_sum := hK
  initial_atom := hInitial
  markov_conditional := hMarkov

omit [Countable E] in
private theorem sourceTransfer_history_measurable (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet (pathHistoryCylinder n a) := by
  have hset : pathHistoryCylinder n a =
      ⋂ i : Fin (n + 1), {ω : ℕ → E | ω i.val = a i} := by
    ext ω
    simp [pathHistoryCylinder]
  rw [hset]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_singleton (a i)).preimage (measurable_pi_apply i.val))

/-- Pull the primitive source Markov conditional rule back from a trajectory
law. This is a transfer construction, not an extra contract on its output. -/
def sourceMarkovProcess_of_trajectory_law
    (μ : Measure Ω) (hprob : IsProbabilityMeasure μ)
    (Y : Ω → ℕ → E) (hY : Measurable Y)
    (L : SourceHomogeneousMarkovPathLaw (E := E))
    (hLaw : Measure.map Y μ = L.measure) : SourceMarkovProcess Ω E where
  measure := μ
  probability := hprob
  trajectory := Y
  measurable_trajectory := hY
  initialLaw := L.initialLaw
  initialLaw_sum := L.initialLaw_sum
  transition := L.transition
  transition_row_sum := L.transition_row_sum
  initial_atom := by
    intro z
    have hs : MeasurableSet {ω : ℕ → E | ω 0 = z} :=
      (measurableSet_singleton z).preimage (measurable_pi_apply 0)
    have h := L.initial_atom z
    rw [← hLaw, Measure.map_apply hY hs] at h
    exact h
  markov_conditional := by
    intro n a y hpos
    have hhistory : L.measure (pathHistoryCylinder n a) =
        μ {ω | ∀ i : Fin (n + 1), Y ω i.val = a i} := by
      rw [← hLaw, Measure.map_apply hY (sourceTransfer_history_measurable n a)]
      rfl
    have hnext : L.measure (sourceHistoryNextEvent n a y) =
        μ {ω | (∀ i : Fin (n + 1), Y ω i.val = a i) ∧ Y ω (n + 1) = y} := by
      have hs : MeasurableSet (sourceHistoryNextEvent n a y) :=
        (sourceTransfer_history_measurable n a).inter
          ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1)))
      rw [← hLaw, Measure.map_apply hY hs]
      rfl
    have hcond := L.markov_conditional n a y (by rw [hhistory]; exact hpos)
    rw [hhistory, hnext] at hcond
    exact hcond

/-- The source same-law assertion on arbitrary sample spaces: a measurable
process with the same trajectory law inherits the original primitive Markov
condition, initial distribution and transition kernel. -/
def sourceMarkovProcess_transfer_same_law
    {Ω' : Type*} [MeasurableSpace Ω'] (S : SourceMarkovProcess Ω E)
    (μ' : Measure Ω') (hprob : IsProbabilityMeasure μ')
    (Y : Ω' → ℕ → E) (hY : Measurable Y)
    (hLaw : Measure.map Y μ' = Measure.map S.trajectory S.measure) :
    SourceMarkovProcess Ω' E :=
  sourceMarkovProcess_of_trajectory_law μ' hprob Y hY (sourceMarkovProcess_pathLaw S) hLaw

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem sourceInitialSupport_exists (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1) :
    ∃ x, 0 < ν x := by
  by_contra h
  push Not at h
  have hzero : ∀ x, ν x = 0 := fun x => le_antisymm (h x) bot_le
  simp [hzero] at hν

/-- Actual source process from only the original initial law and stochastic
transition rows. A support state supplies the sampler fallback, rather than
adding a nonempty/default hypothesis to the source characterization. -/
def sourceMarkovProcess_from_initial_kernel
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    SourceMarkovProcess (ℕ → E) E := by
  let default := Classical.choose (sourceInitialSupport_exists ν hν)
  let L := canonicalSourceLaw ν hν K hK default
  exact sourceMarkovProcess_of_trajectory_law L.measure L.probability id measurable_id L (by simp)

/-- The original pair (ν,K) defines an actual source process law, and every
source process on arbitrary Ω with that pair has this trajectory law. -/
theorem sourceMarkov_initial_kernel_exists_unique_law
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    ∃ S : SourceMarkovProcess (ℕ → E) E,
      S.initialLaw = ν ∧ S.transition = K ∧
      ∀ R : SourceMarkovProcess Ω E, R.initialLaw = ν → R.transition = K →
        Measure.map R.trajectory R.measure = Measure.map S.trajectory S.measure := by
  let S := sourceMarkovProcess_from_initial_kernel ν hν K hK
  refine ⟨S, rfl, rfl, ?_⟩
  intro R hνR hKR
  exact sourceMarkovProcess_law_unique R S hνR hKR

end ProSto.Markov
