import ProSto.Markov.FiniteSetSuccessiveReturnTimes

/-! `critrecpos`: the actual inter-return duration is the literal first
positive hit on the shifted original path, including infinite excursions. -/
open MeasureTheory Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

theorem positiveSetVisitCount_zero_iff (F : Set E) (ω : ℕ → E) (n : ℕ) :
    positiveSetVisitCount F ω n=0 ↔ ∀ k,0<k → k≤n → ω k∉F := by
  unfold positiveSetVisitCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro h k hk hkn hmem
    have hi : k-1∈Finset.range n := Finset.mem_range.mpr (by omega)
    have he : k-1+1=k := by omega
    exact h hi (by simpa only [he] using hmem)
  · intro h i hirange hi
    exact h (i+1) (by omega) (by have := Finset.mem_range.mp hirange; omega) hi

theorem actualSuccessiveSetReturn_eq_some_iff (F : Set E) (k t : ℕ) (ω : ℕ → E) :
    actualSuccessiveSetReturn F k ω=some t ↔
      k≤positiveSetVisitCount F ω t ∧ ∀ n,n<t → positiveSetVisitCount F ω n<k := by
  constructor
  · exact actualSuccessiveSetReturn_spec F k t ω
  · intro h
    have hex : ∃ n,k≤positiveSetVisitCount F ω n := ⟨t,h.1⟩
    have he : Nat.find hex=t := by
      apply le_antisymm (Nat.find_min' hex h.1)
      by_contra hn
      exact (not_le_of_gt (h.2 _ (by omega))) (Nat.find_spec hex)
    simp only [actualSuccessiveSetReturn,dite_eq_left hex,he]

theorem actualSuccessiveSetReturn_count (F : Set E) (k t : ℕ) (ω : ℕ → E)
    (ht : actualSuccessiveSetReturn F k ω=some t) : positiveSetVisitCount F ω t=k := by
  by_cases hk : k=0
  · subst k
    have he : t=0 := Option.some.inj (ht.symm.trans (actualSuccessiveSetReturn_zero F ω))
    simp [he]
  · exact (actualSuccessiveSetReturn_endpoint F k t ω (by omega) ht).2.2

/-- A literal finite first hit contributes precisely one visit; its proper
positive-time prefixes contribute none. -/
theorem firstPositiveSetHit_count (F : Set E) (ω : ℕ → E) (u : ℕ)
    (hu : actualFirstPositiveSetHit F ω=some u) :
    positiveSetVisitCount F ω u=1 ∧ ∀ n,n<u → positiveSetVisitCount F ω n=0 := by
  have hs := (actualFirstPositiveSetHit_eq_some_iff F ω u).mp hu
  have hb : ∀ n,n<u → positiveSetVisitCount F ω n=0 := by
    intro n hn
    apply (positiveSetVisitCount_zero_iff F ω n).mpr
    intro k hk hkn
    exact hs.2.2 k hk (by omega)
  refine ⟨?_,hb⟩
  cases u with
  | zero => omega
  | succ u =>
    rw [positiveSetVisitCount_succ,hb u (by omega),ite_eq_left hs.2.1]

/-- Exact next-return recursion on each finite current-return fiber. The
Option map preserves infinity rather than assigning an arbitrary duration. -/
theorem actualSuccessiveSetReturn_step (F : Set E) (k t : ℕ) (ω : ℕ → E)
    (ht : actualSuccessiveSetReturn F k ω=some t) :
    actualSuccessiveSetReturn F (k+1) ω=
      (actualFirstPositiveSetHit F (fun i => ω (t+i))).map (fun u => t+u) := by
  have hct := actualSuccessiveSetReturn_count F k t ω ht
  have hbefore := (actualSuccessiveSetReturn_spec F k t ω ht).2
  cases hu : actualFirstPositiveSetHit F (fun i => ω (t+i)) with
  | none =>
    have hs := actualFirstPositiveSetHit_spec F (fun i => ω (t+i))
    rw [hu] at hs
    have hc (n : ℕ) : positiveSetVisitCount F ω n≤k := by
      by_cases hn : n<t
      · exact (hbefore n hn).le
      · have hnt : t≤n := by omega
        have hz := (positiveSetVisitCount_zero_iff F (fun i => ω (t+i)) (n-t)).mpr
          (fun i hi _ => hs i hi)
        have he := positiveSetVisitCount_add F ω t (n-t)
        rw [Nat.add_sub_of_le hnt,hct,hz,add_zero] at he
        exact he.le
    have hnone : ¬∃ n,k+1≤positiveSetVisitCount F ω n := by
      rintro ⟨n,hn⟩
      have := hc n
      omega
    simpa [actualSuccessiveSetReturn] using hc
  | some u =>
    have hcount := firstPositiveSetHit_count F (fun i => ω (t+i)) u hu
    apply (actualSuccessiveSetReturn_eq_some_iff F (k+1) (t+u) ω).mpr
    constructor
    · rw [positiveSetVisitCount_add,hct,hcount.1]
    · intro n hn
      by_cases hnt : n<t
      · have := hbefore n hnt
        omega
      · have htn : t≤n := by omega
        have hz := hcount.2 (n-t) (by omega)
        have he := positiveSetVisitCount_add F ω t (n-t)
        rw [Nat.add_sub_of_le htn,hct,hz,add_zero] at he
        omega

/-- Successive return times are increasing as extended stopping times. -/
theorem actualSuccessiveSetReturnTime_monotone (F : Set E) (ω : ℕ → E) :
    Monotone (fun k => actualSuccessiveSetReturnTime F k ω) := by
  intro j k hjk
  cases hk : actualSuccessiveSetReturn F k ω with
  | none => simp [actualSuccessiveSetReturnTime,hk]
  | some t =>
    have hc := (actualSuccessiveSetReturn_spec F k t ω hk).1
    have hj := (actualSuccessiveSetReturnTime_le_iff F j t ω).mpr (hjk.trans hc)
    simpa only [actualSuccessiveSetReturnTime,hk] using hj

end ProSto.Markov
