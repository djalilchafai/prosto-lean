import ProSto.Markov.ConstructCmCanonicalMarginals
import ProSto.Markov.GreenPotentialFirstHit

/-!
# Actual positive first hits are stopping times

Source: `ch-markov.tex:MarkovGH` and `inv-irr`. The actual least positive hit
is encoded as WithTop for the general stopping-time theorem. It is a stopping
time for the canonical natural filtration because its finite-horizon event
is a condition on the observed finite prefix.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The actual positive hit satisfies the source hit-time contract on every
path, regardless of its initial state. -/
theorem actualFirstReturn_isFirstHitFamily :
    IsFirstHitFamily (actualFirstReturn (E := E)) := by
  classical
  intro x ω
  unfold IsFirstHitTime actualFirstReturn
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
      fun k hk hkt hx => Nat.find_min h hkt ⟨hk, hx⟩⟩
  · intro n hn hx
    exact h ⟨n, hn, hx⟩

/-- The same actual positive hitting time with infinity represented by top. -/
def actualPositiveHitTime (x : E) (ω : ℕ → E) : WithTop ℕ :=
  match actualFirstReturn x ω with
  | none => ⊤
  | some t => t

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Hitting by n is the complement of survival through n. -/
theorem actualPositiveHitTime_le_iff_not_before (x : E) (ω : ℕ → E) (n : ℕ) :
    actualPositiveHitTime x ω ≤ (n : WithTop ℕ) ↔
      ¬ beforeReturnTime (actualFirstReturn x) n ω := by
  cases h : actualFirstReturn x ω <;> simp [actualPositiveHitTime, beforeReturnTime, h, not_lt]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The exact finite-horizon observable event of a positive hit. -/
theorem actualPositiveHitTime_le_iff (x : E) (ω : ℕ → E) (n : ℕ) :
    actualPositiveHitTime x ω ≤ (n : WithTop ℕ) ↔
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ω k = x := by
  rw [actualPositiveHitTime_le_iff_not_before, before_actualFirstReturn_iff]
  push Not
  rfl

/-- The actual positive first hit is a stopping time of the natural observed
prefix filtration, derived directly from its finite-horizon event. -/
theorem actualPositiveHitTime_isStoppingTime (x : E) :
    IsStoppingTime (constructCmNaturalPathFiltration (E := E)) (actualPositiveHitTime x) := by
  intro n
  change MeasurableSet[MeasurableSpace.comap
    (ProSto.Poisson.nonExplosionPathPrefixE n) MeasurableSpace.pi]
      {ω : ℕ → E | actualPositiveHitTime x ω ≤ (n : WithTop ℕ)}
  rw [MeasurableSpace.measurableSet_comap]
  let C : Set (Fin (n + 1) → E) := {a | ∃ k : Fin (n + 1), 0 < k.val ∧ a k = x}
  refine ⟨C, (Set.to_countable C).measurableSet, ?_⟩
  ext ω
  change (∃ k : Fin (n + 1), 0 < k.val ∧ ω k.val = x) ↔
    actualPositiveHitTime x ω ≤ (n : WithTop ℕ)
  rw [actualPositiveHitTime_le_iff]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k.val, hk, by omega, hx⟩
  · rintro ⟨k, hk, hkn, hx⟩
    exact ⟨⟨k, by omega⟩, hk, hx⟩

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The finite stopped-endpoint event at a genuine positive hit is exactly
the event that the hit occurs; its endpoint is automatic. -/
theorem actualPositiveHitTime_endpoint_eq_hit (x : E) :
    constructCmStoppedAtEndpoint (actualPositiveHitTime x) Set.univ x =
      {ω : ℕ → E | (actualFirstReturn x ω).isSome} := by
  ext ω
  have hfirst := actualFirstReturn_isFirstHitFamily x ω
  cases h : actualFirstReturn x ω with
  | none => simp [constructCmStoppedAtEndpoint, constructCmFiniteStoppedEndpoint,
      actualPositiveHitTime, h]
  | some t =>
    simp only [IsFirstHitTime, h] at hfirst
    simp [constructCmStoppedAtEndpoint, constructCmFiniteStoppedEndpoint,
      constructCmRandomTimeShift, actualPositiveHitTime, h, hfirst.2.1]

end ProSto.Markov
