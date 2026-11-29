import ProSto.Martingales.StoppingTimeMinMax
import ProSto.Martingales.StoppingTimeCountableLimits
import Mathlib.Order.LiminfLimsup

/-!
# Items (i)–(ii) of “Propriétés des temps d'arrêt et tribu d'arrêt”

Source: `ch-martingales.tex:1218–1221` and proof lines 1263–1268. Stopping
times take values in `WithTop ℕ` (`⊤` is the source's `+∞`) and are stopping
for the original filtration. The sublevel identities of the proof are stated
and the liminf/limsup are Mathlib's `Filter.liminf`/`Filter.limsup` along
`atTop`, valued in the complete lattice `WithTop ℕ`.
-/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)

/-! ## Items (i) and (ii) -/

/-- Proof of (i), line 1263: the sublevel identities for `S ∧ T` and `S ∨ T`. -/
theorem source_stopping_min_max_sublevels (S T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | min (S ω) (T ω) ≤ n} = {ω | S ω ≤ n} ∪ {ω | T ω ≤ n} ∧
    {ω | max (S ω) (T ω) ≤ n} = {ω | S ω ≤ n} ∩ {ω | T ω ≤ n} := by
  constructor <;> ext ω <;> simp [min_le_iff]

/-- Item (i): `S ∧ T` and `S ∨ T` are stopping times. -/
theorem source_stopping_min_max (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T) :
    IsStoppingTime ℱ (fun ω => min (S ω) (T ω)) ∧
      IsStoppingTime ℱ (fun ω => max (S ω) (T ω)) :=
  ⟨isStoppingTime_min ℱ S T hS hT, isStoppingTime_max ℱ S T hS hT⟩

theorem source_iInf_withTopNat_le_iff {ι : Sort*} (f : ι → WithTop ℕ) (n : ℕ) :
    (⨅ i, f i) ≤ n ↔ ∃ i, f i ≤ n := by
  constructor
  · intro h
    by_contra hnot
    have hlower : ((n + 1 : ℕ) : WithTop ℕ) ≤ ⨅ i, f i :=
      le_iInf fun i => by
        have hi : (n : WithTop ℕ) < f i := lt_of_not_ge fun hi => hnot ⟨i, hi⟩
        cases hfi : f i with
        | top => simp
        | coe j =>
          rw [hfi] at hi
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hi))
    have h2 := hlower.trans h
    norm_cast at h2
    omega
  · rintro ⟨i, hi⟩
    exact (iInf_le f i).trans hi

/-- Proof of (ii), lines 1265–1268: the four sublevel identities. -/
theorem source_stopping_countable_sublevels (T : ℕ → Ω → WithTop ℕ) (n : ℕ) :
    {ω | (⨅ k, T k ω) ≤ n} = ⋃ k, {ω | T k ω ≤ n} ∧
    {ω | liminf (fun k => T k ω) atTop ≤ n} = ⋂ m, ⋃ k ≥ m, {ω | T k ω ≤ n} ∧
    {ω | (⨆ k, T k ω) ≤ n} = ⋂ k, {ω | T k ω ≤ n} ∧
    {ω | limsup (fun k => T k ω) atTop ≤ n} = ⋃ m, ⋂ k ≥ m, {ω | T k ω ≤ n} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ω
  · simp only [mem_ofPred_eq, mem_iUnion]
    exact source_iInf_withTopNat_le_iff _ n
  · simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, liminf_eq_iSup_iInf_of_nat, iSup_le_iff]
    refine forall_congr' fun m => ?_
    rw [iInf_subtype', source_iInf_withTopNat_le_iff]
    simp
  · simp
  · simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, limsup_eq_iInf_iSup_of_nat,
      source_iInf_withTopNat_le_iff, iSup_le_iff]

/-- Item (ii): countable infimum, supremum, liminf and limsup of stopping
times, with Mathlib's `liminf`/`limsup` along `atTop` in `WithTop ℕ`. -/
theorem source_stopping_countable_limits (T : ℕ → Ω → WithTop ℕ)
    (hT : ∀ k, IsStoppingTime ℱ (T k)) :
    IsStoppingTime ℱ (fun ω => ⨅ k, T k ω) ∧ IsStoppingTime ℱ (fun ω => ⨆ k, T k ω) ∧
    IsStoppingTime ℱ (fun ω => liminf (fun k => T k ω) atTop) ∧
    IsStoppingTime ℱ (fun ω => limsup (fun k => T k ω) atTop) := by
  refine ⟨isStoppingTime_countableInf ℱ T hT, isStoppingTime_countableSup ℱ T hT,
    fun n => ?_, fun n => ?_⟩
  · change MeasurableSet[ℱ n] {ω | liminf (fun k => T k ω) atTop ≤ n}
    rw [(source_stopping_countable_sublevels T n).2.1]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hT k n
  · change MeasurableSet[ℱ n] {ω | limsup (fun k => T k ω) atTop ≤ n}
    rw [(source_stopping_countable_sublevels T n).2.2.2]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => hT k n

end ProSto.Martingales
