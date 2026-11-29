import Mathlib.Probability.Process.HittingTime

/-! The finite and infinite decision events and the exact first-hit fibers. -/
open MeasureTheory Set
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ)

theorem source_stopping_time_fibers (T : Ω → WithTop ℕ) :
    (IsStoppingTime F T ↔ ∀ n : ℕ, MeasurableSet[F n] {ω | T ω = n}) ∧
    (∀ n : ℕ, {ω | T ω ≤ n} = ⋃ k ≤ n, {ω | T ω = (k : WithTop ℕ)}) ∧
    {ω | T ω = ⊤} = (⋃ k : ℕ, {ω | T ω = k})ᶜ ∧
    (IsStoppingTime F T → MeasurableSet[⨆ k, F k] {ω | T ω = ⊤}) := by
  have he : {ω | T ω = ⊤} = (⋃ k : ℕ, {ω | T ω = k})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion]
    cases T ω with
    | top => simp
    | coe k =>
      simp only [Nat.cast_withTop, WithTop.coe_ne_top, WithTop.coe_inj]
      exact ⟨False.elim, fun h => h ⟨k, rfl⟩⟩
  refine ⟨⟨fun ht n => ht.measurableSet_eq n,isStoppingTime_of_measurableSet_eq⟩,?_,he,?_⟩
  · intro n
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    cases T ω with
    | top => simp
    | coe k => simp
  · intro ht
    rw [he]
    exact (MeasurableSet.iUnion fun k => (le_iSup (fun j => F j) k) _
      (ht.measurableSet_eq k)).compl

theorem source_first_hit_fibers (X : ℕ → Ω → ℝ) (ha : Adapted F X) (C : Set ℝ)
    (hm : MeasurableSet C) :
    let T := hittingAfter X C 0
    IsStoppingTime F T ∧
    (∀ n : ℕ, {ω | T ω = n} = (⋂ k < n, (X k ⁻¹' C)ᶜ) ∩ (X n ⁻¹' C) ∧
      MeasurableSet[F n] {ω | T ω = n}) ∧
    (∀ ω, T ω = ⊤ ↔ ∀ k, X k ω ∉ C) := by
  intro T
  have hs : IsStoppingTime F T := ha.isStoppingTime_hittingAfter hm
  refine ⟨hs,fun n => ⟨?_,hs.measurableSet_eq n⟩,fun ω => by simp [T,hittingAfter_eq_top_iff]⟩
  ext ω
  simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,mem_preimage]
  change hittingAfter X C 0 ω = _ ↔ _
  rw [Nat.cast_withTop,le_antisymm_iff,hittingAfter_le_iff,← not_lt, hittingAfter_lt_iff]
  simp only [mem_Icc,mem_Ico,Nat.zero_le,true_and,not_exists,not_and]
  constructor
  · rintro ⟨⟨k,hkn,hk⟩,hp⟩
    exact ⟨hp,by obtain rfl := le_antisymm hkn (le_of_not_gt fun h => hp k h hk); exact hk⟩
  · rintro ⟨hp,hn⟩
    exact ⟨⟨n,le_rfl,hn⟩,hp⟩

end ProSto.Martingales
