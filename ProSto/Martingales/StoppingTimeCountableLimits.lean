import Mathlib.Probability.Process.Stopping

/-!
# Countable infima, suprema, liminf and limsup of stopping times

Source: `ch-martingales.tex`, lemma “Propriétés des temps d'arrêt et tribu
d'arrêt”, item (ii), lines 1220–1221 and proof lines 1265–1268. Each result
below proves the source's sublevel identity and then applies the corresponding
countable union/intersection closure of `ℱ n`. Stopping times take values in
`WithTop ℕ`, with `{ω | T ω ≤ n}` required to belong to `ℱ n`.
-/

open MeasureTheory WithTop

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)

/-- Pointwise infimum of a sequence of extended-natural-valued times. -/
noncomputable def stoppingTimeInf (T : ℕ → Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  fun ω => ⨅ k, T k ω

/-- Pointwise supremum of a sequence of extended-natural-valued times. -/
noncomputable def stoppingTimeSup (T : ℕ → Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  fun ω => ⨆ k, T k ω

/-- Liminf, written as the supremum of tail infima. -/
noncomputable def stoppingTimeLiminf (T : ℕ → Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  fun ω => ⨆ m, ⨅ k : {k : ℕ // m ≤ k}, T k.1 ω

/-- Limsup, written as the infimum of tail suprema. -/
noncomputable def stoppingTimeLimsup (T : ℕ → Ω → WithTop ℕ) : Ω → WithTop ℕ :=
  fun ω => ⨅ m, ⨆ k : {k : ℕ // m ≤ k}, T k.1 ω

private theorem iInf_withTopNat_le_iff {ι : Sort*} (f : ι → WithTop ℕ) (n : ℕ) :
    (⨅ i, f i) ≤ n ↔ ∃ i, f i ≤ n := by
  constructor
  · intro h
    by_contra hnot
    have hlarge : ∀ i, (n : WithTop ℕ) < f i := by
      intro i
      exact lt_of_not_ge (fun hi => hnot ⟨i, hi⟩)
    have hlower : (Nat.succ n : WithTop ℕ) ≤ ⨅ i, f i :=
      le_iInf fun i => by
        cases hfi : f i with
        | top => simp
        | coe j =>
          have hj : n < j := by
            simpa [hfi] using hlarge i
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_iff.mpr hj)
    have : (Nat.succ n : WithTop ℕ) ≤ n := hlower.trans h
    exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))) this
  · rintro ⟨i, hi⟩
    exact (iInf_le f i).trans hi

/-- The countable infimum of stopping times is a stopping time, using the
source identity `{infₖ Tₖ ≤ n} = ⋃ₖ {Tₖ ≤ n}`. -/
theorem isStoppingTime_countableInf
    (T : ℕ → Ω → WithTop ℕ) (hT : ∀ k, IsStoppingTime ℱ (T k)) :
    IsStoppingTime ℱ (stoppingTimeInf T) := by
  intro n
  have hSublevel : {ω : Ω | stoppingTimeInf T ω ≤ n} =
      ⋃ k, {ω : Ω | T k ω ≤ n} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact iInf_withTopNat_le_iff _ _
  change MeasurableSet[ℱ n] {ω : Ω | stoppingTimeInf T ω ≤ n}
  rw [hSublevel]
  exact MeasurableSet.iUnion fun k => hT k n

/-- The countable supremum of stopping times is a stopping time, using the
source identity `{supₖ Tₖ ≤ n} = ⋂ₖ {Tₖ ≤ n}`. -/
theorem isStoppingTime_countableSup
    (T : ℕ → Ω → WithTop ℕ) (hT : ∀ k, IsStoppingTime ℱ (T k)) :
    IsStoppingTime ℱ (stoppingTimeSup T) := by
  intro n
  have hSublevel : {ω : Ω | stoppingTimeSup T ω ≤ n} =
      ⋂ k, {ω : Ω | T k ω ≤ n} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact iSup_le_iff
  change MeasurableSet[ℱ n] {ω : Ω | stoppingTimeSup T ω ≤ n}
  rw [hSublevel]
  exact MeasurableSet.iInter fun k => hT k n

/-- The liminf of stopping times is a stopping time, using the source identity
`{liminfₖ Tₖ ≤ n} = ⋂ₘ ⋃ₖ≥ₘ {Tₖ ≤ n}`. -/
theorem isStoppingTime_countableLiminf
    (T : ℕ → Ω → WithTop ℕ) (hT : ∀ k, IsStoppingTime ℱ (T k)) :
    IsStoppingTime ℱ (stoppingTimeLiminf T) := by
  intro n
  have hSublevel : {ω : Ω | stoppingTimeLiminf T ω ≤ n} =
      ⋂ m, ⋃ k : {k : ℕ // m ≤ k}, {ω : Ω | T k.1 ω ≤ n} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      stoppingTimeLiminf, iSup_le_iff]
    constructor
    · intro h m
      rcases (iInf_withTopNat_le_iff _ _).1 (h m) with ⟨k, hk⟩
      exact ⟨k, hk⟩
    · intro h m
      rcases h m with ⟨k, hk⟩
      exact (iInf_withTopNat_le_iff _ _).2 ⟨k, hk⟩
  change MeasurableSet[ℱ n] {ω : Ω | stoppingTimeLiminf T ω ≤ n}
  rw [hSublevel]
  exact MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun k => hT k.1 n

/-- The limsup of stopping times is a stopping time, using the source identity
`{limsupₖ Tₖ ≤ n} = ⋃ₘ ⋂ₖ≥ₘ {Tₖ ≤ n}`. -/
theorem isStoppingTime_countableLimsup
    (T : ℕ → Ω → WithTop ℕ) (hT : ∀ k, IsStoppingTime ℱ (T k)) :
    IsStoppingTime ℱ (stoppingTimeLimsup T) := by
  intro n
  have hSublevel : {ω : Ω | stoppingTimeLimsup T ω ≤ n} =
      ⋃ m, ⋂ k : {k : ℕ // m ≤ k}, {ω : Ω | T k.1 ω ≤ n} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      stoppingTimeLimsup, iInf_withTopNat_le_iff, iSup_le_iff]
  change MeasurableSet[ℱ n] {ω : Ω | stoppingTimeLimsup T ω ≤ n}
  rw [hSublevel]
  exact MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun k => hT k.1 n

end ProSto.Martingales
