import ProSto.Martingales.SourceStoppingTimeFibers

/-! Last visits through a finite horizon and the first positive hit shifted back one step. -/
open MeasureTheory Set
namespace ProSto.Martingales
noncomputable section

/-- Return the largest observed hit, using infinity for the absence of any hit. -/
def sourceLastVisit {Ω : Type*} (X : ℕ → Ω → ℝ) (C : Set ℝ) (N : ℕ) (ω : Ω) : WithTop ℕ := by
  classical
  let hits := (Finset.range (N+1)).filter fun k => X k ω ∈ C
  exact if h : hits.Nonempty then ↑(hits.max' h) else ⊤

theorem source_last_visit_fiber {Ω : Type*} (X : ℕ → Ω → ℝ) (C : Set ℝ) (n N : ℕ) (hn : n ≤ N) :
    {ω | sourceLastVisit X C N ω = n} =
      (X n ⁻¹' C) ∩ ⋂ k, ⋂ (_ : n < k), ⋂ (_ : k ≤ N), (X k ⁻¹' C)ᶜ := by
  classical
  ext ω
  let hits := (Finset.range (N+1)).filter fun k => X k ω ∈ C
  have mem (k : ℕ) : k ∈ hits ↔ k ≤ N ∧ X k ω ∈ C := by simp [hits]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
  change (if h : hits.Nonempty then (↑(hits.max' h) : WithTop ℕ) else ⊤) = ↑n ↔ _
  by_cases h : hits.Nonempty
  · simp only [dite_eq_left h, Nat.cast_withTop, WithTop.coe_inj]
    constructor
    · intro he
      have mh := hits.max'_mem h
      rw [he] at mh
      exact ⟨((mem n).mp mh).2, fun k hnk hk hX =>
        (not_lt_of_ge (he ▸ hits.le_max' k ((mem k).mpr ⟨hk,hX⟩))) hnk⟩
    · rintro ⟨hX, hlast⟩
      exact le_antisymm (hits.max'_le h n fun k hk => by
        obtain ⟨hN,hkX⟩ := (mem k).mp hk
        exact le_of_not_gt fun hnk => hlast k hnk hN hkX)
        (hits.le_max' n ((mem n).mpr ⟨hn,hX⟩))
  · rw [dite_eq_right h]
    exact ⟨fun he => False.elim (WithTop.top_ne_coe he),
      fun hx => False.elim (h ⟨n,(mem n).mpr ⟨hn,hx.1⟩⟩)⟩

/-- Paths with the same history through time n make the same first-entry decision. -/
theorem source_first_hit_decision_uses_prefix {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (ha : Adapted F X) (C : Set ℝ) (hc : MeasurableSet C)
    (n : ℕ) (ω η : Ω) (h : ∀ k ≤ n, X k ω = X k η) :
    hittingAfter X C 0 ω = n ↔ hittingAfter X C 0 η = n := by
  have e := ((source_first_hit_fibers F X ha C hc).2.1 n).1
  have f (x : Ω) : hittingAfter X C 0 x = n ↔ (∀ k < n, X k x ∉ C) ∧ X n x ∈ C := by
    change x ∈ {z | hittingAfter X C 0 z = n} ↔ _
    rw [e]
    simp
  rw [f, f, h n le_rfl]
  exact and_congr_left fun _ => forall_congr' fun k => forall_congr' fun hk => by rw [h k hk.le]

/-- The hidden bit is revealed at time one. -/
private def bitFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' := by intro i j hij; by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp_all
  le' _ := le_top

private theorem bit_fiber_hidden (b : Bool) : ¬ MeasurableSet[bitFiltration 0] ({b} : Set Bool) := by
  change ¬ MeasurableSet[⊥] ({b} : Set Bool)
  rw [MeasurableSpace.measurableSet_bot_iff]
  rintro (he | he)
  · exact (singleton_nonempty b).ne_empty he
  · have h : (!b) ∈ ({b} : Set Bool) := he ▸ mem_univ _
    cases b <;> simp at h

private theorem bit_adapted (X : ℕ → Bool → ℝ) (hx : X 0 = fun _ => 1) :
    Adapted bitFiltration X := by
  intro n
  cases n with
  | zero => rw [hx]; exact measurable_const
  | succ k => exact fun _ _ => trivial

/-- For every positive horizon, time zero was certainly a hit and the hidden bit
determines whether it was the last hit. -/
theorem source_last_visit_not_stopping (N : ℕ) (hN : 0 < N) :
    ∃ (F : Filtration ℕ (⊤ : MeasurableSpace Bool)) (X : ℕ → Bool → ℝ),
      Adapted F X ∧ (∀ ω, X 0 ω ∈ ({1} : Set ℝ)) ∧
      ¬ IsStoppingTime F (sourceLastVisit X {1} N) := by
  let X (n : ℕ) (ω : Bool) : ℝ := if n=0 ∨ (n=1 ∧ ω=true) then 1 else 0
  refine ⟨bitFiltration,X,bit_adapted X (by funext; simp [X]),by simp [X],?_⟩
  intro ht
  have hs := ht.measurableSet_eq 0
  have he : {ω | sourceLastVisit X {1} N ω = 0} = {false} := by
    rw [show (0 : WithTop ℕ) = ↑(0 : ℕ) by rfl, source_last_visit_fiber X {1} 0 N (Nat.zero_le _)]
    ext ω
    cases ω with
    | false => simp [X]; omega
    | true =>
      simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff, mem_singleton_iff]
      simp [X]
      exact ⟨1,by omega,by omega,by simp⟩
  exact bit_fiber_hidden false (he ▸ hs)

theorem source_first_positive_hit_shift_not_stopping :
    ∃ (F : Filtration ℕ (⊤ : MeasurableSpace Bool)) (X : ℕ → Bool → ℝ) (T : Bool → ℕ),
      Adapted F X ∧ (∀ ω, (T ω : WithTop ℕ) = hittingAfter X {1} 1 ω) ∧
      (∀ ω, 1 ≤ T ω) ∧ IsStoppingTime F (fun ω => (T ω : WithTop ℕ)) ∧
      ¬ IsStoppingTime F (fun ω => ((T ω - 1 : ℕ) : WithTop ℕ)) := by
  let X (n : ℕ) (ω : Bool) : ℝ := if n=1 ∧ ω=false then 0 else 1
  let T (ω : Bool) : ℕ := if ω then 1 else 2
  have ha := bit_adapted X (by funext; simp [X])
  have ht (ω : Bool) : (T ω : WithTop ℕ) = hittingAfter X {1} 1 ω := by
    apply le_antisymm
    · rw [← not_lt]
      change ¬ hittingAfter X {1} 1 ω < ↑(T ω)
      rw [Nat.cast_withTop, hittingAfter_lt_iff]
      rintro ⟨j, ⟨hj,hj'⟩, hX⟩
      cases ω <;> simp [T,X] at * <;> omega
    · apply hittingAfter_le_of_mem
      · cases ω <;> simp [T]
      · cases ω <;> simp [T,X]
  refine ⟨bitFiltration,X,T,ha,ht,fun ω => by cases ω <;> simp [T],?_,?_⟩
  · simpa only [funext ht] using ha.isStoppingTime_hittingAfter (n := 1) (measurableSet_singleton (1 : ℝ))
  · intro hs
    have he : {ω | ((T ω - 1 : ℕ) : WithTop ℕ) = 0} = {true} := by
      ext ω; cases ω <;> simp [T]
    exact bit_fiber_hidden true (he ▸ hs.measurableSet_eq 0)

end
end ProSto.Martingales
