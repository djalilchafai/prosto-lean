import ProSto.Martingales.SnellFiniteHorizonRecurrence

/-!
# The first contact time of the finite-horizon Snell envelope

Source: `ch-martingales.tex`, theorem `snell`, item (iii), proof lines
1020–1021. The source defines `T_*` as the first time `Y_n = X_n` on
`0 ≤ n ≤ N`. Since the recurrence gives `Y_N = X_N`, the contact set is
nonempty. Its sublevel event is the finite union of the contact events up to
that time; adaptedness makes each such event measurable at the current time.
-/

open MeasureTheory

namespace ProSto.Martingales

private theorem snell_contact_exists
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) :
    ∃ n, snellBackwardValue μ ℱ X N n ω = X n ω := by
  refine ⟨N, ?_⟩
  rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]

/-- The first contact with the payoff, chosen from the nonempty set of contact
times. The terminal time is always a contact by the backward recursion. -/
noncomputable def snellFirstContactTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) : ℕ :=
  Nat.find (snell_contact_exists μ ℱ X N ω)

/-- A sublevel event for the first-contact time is exactly the finite union of
contact events with indices at most both `k` and the horizon. -/
private theorem snellFirstContactTime_le_iff_finite_contact
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N k : ℕ)
    (ω : Ω) :
    snellFirstContactTime μ ℱ X N ω ≤ k ↔
      ∃ n ∈ Finset.range (min (k + 1) (N + 1)),
        snellBackwardValue μ ℱ X N n ω = X n ω := by
  classical
  let hcontact := snell_contact_exists μ ℱ X N ω
  let T := snellFirstContactTime μ ℱ X N ω
  constructor
  · intro hTk
    have hTcontact : snellBackwardValue μ ℱ X N T ω = X T ω := by
      exact Nat.find_spec hcontact
    have hNcontact : snellBackwardValue μ ℱ X N N ω = X N ω := by
      rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
    have hTN : T ≤ N := by
      apply Nat.find_min' hcontact
      exact hNcontact
    refine ⟨T, Finset.mem_range.mpr ?_, hTcontact⟩
    omega
  · rintro ⟨n, hn, hcontactn⟩
    have hTn : T ≤ n := Nat.find_min' hcontact hcontactn
    have hnlt := Finset.mem_range.mp hn
    omega

/-- The first contact of the Snell envelope and payoff is a stopping time,
provided the payoff is adapted through the finite horizon. The envelope's
adaptedness follows from item (i), via its supermartingale construction. -/
theorem snellFirstContactTime_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hXadapted : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (X n))
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ) :
    ∀ k, MeasurableSet[ℱ k]
      {ω | snellFirstContactTime μ ℱ X N ω ≤ k} := by
  classical
  intro k
  let Y := snellBackwardValue μ ℱ X N
  let s := Finset.range (min (k + 1) (N + 1))
  let contact : ℕ → Set Ω := fun n => {ω | Y n ω = X n ω}
  have hYsuper : Supermartingale Y ℱ μ := by
    dsimp [Y]
    exact snellBackwardValue_supermartingale μ ℱ X N hXadapted hXint
  have hcontact_meas (n : ℕ) (hn : n ∈ s) :
      MeasurableSet[ℱ k] (contact n) := by
    have hnlt := Finset.mem_range.mp hn
    have hnN : n ≤ N := by dsimp [s] at hn; have := Finset.mem_range.mp hn; omega
    have hnk : n ≤ k := by dsimp [s] at hn; have := Finset.mem_range.mp hn; omega
    have hYmeas : Measurable[ℱ k] (Y n) :=
      (hYsuper.stronglyAdapted n).mono (ℱ.mono hnk) |>.measurable
    have hXmeas : Measurable[ℱ k] (X n) :=
      (hXadapted n hnN).mono (ℱ.mono hnk) |>.measurable
    change MeasurableSet[ℱ k] {ω | Y n ω = X n ω}
    exact measurableSet_eq_fun hYmeas hXmeas
  have hfiniteUnion : MeasurableSet[ℱ k] (⋃ n ∈ s, contact n) :=
    Finset.measurableSet_biUnion s hcontact_meas
  have hset : {ω | snellFirstContactTime μ ℱ X N ω ≤ k} =
      ⋃ n ∈ s, contact n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    simpa [s, contact, Y] using
      (snellFirstContactTime_le_iff_finite_contact μ ℱ X N k ω)
  rw [hset]
  exact hfiniteUnion

end ProSto.Martingales
