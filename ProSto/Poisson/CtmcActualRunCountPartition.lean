import ProSto.Poisson.CtmcActualRunHistoryWeights

/-! Partition every finite actual jump-state prefix by its unique vector
of positive holding counts. Empty prefixes and missing later exits remain
explicit; there is no finite-all-jumps assumption. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

def sourceCtmcExtendRunCounts {r : ℕ} (m : Fin r → ℕ) (j : ℕ) : ℕ :=
  if h : j < r then m ⟨j,h⟩ else 0

def sourceCtmcFiniteJumpStateEvent {E : Type*} (x : ℕ → E) (r : ℕ) : Set (ℕ → E) :=
  {z | ∀ j, j ≤ r → ∃ u : ℕ, sourceCtmcEmbeddedIndex z j = (u : WithTop ℕ) ∧ z u = x j}

theorem sourceCtmcRunAtom_subset_finite_state {E : Type*} (x : ℕ → E)
    (m : ℕ → ℕ) (r : ℕ) : sourceCtmcRunAtom x m r ⊆ sourceCtmcFiniteJumpStateEvent x r := by
  intro z hz j hj
  exact ⟨sourceCtmcRunBoundary m j,hz j hj⟩

theorem sourceCtmc_finite_state_eq_union_counts {E : Type*} (x : ℕ → E) (r : ℕ) :
    sourceCtmcFiniteJumpStateEvent x r =
      ⋃ m : Fin r → ℕ, sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r := by
  ext z
  constructor
  · intro hz
    let u : ℕ → ℕ := fun j => (sourceCtmcEmbeddedIndex z j).untopD 0
    have hU (j : ℕ) (hj : j ≤ r) : sourceCtmcEmbeddedIndex z j = (u j : WithTop ℕ) := by
      obtain ⟨v,hv,_⟩ := hz j hj
      dsimp only [u]
      rw [hv]
      rfl
    have hstep (j : ℕ) (hj : j < r) : u j < u (j+1) :=
      sourceCtmcEmbeddedIndex_strict_of_finite_next z j (u j) (u (j+1)) (hU j (by omega)) (hU (j+1) (by omega))
    let m : Fin r → ℕ := fun j => u (j.val+1)-u j.val-1
    have hb : ∀ j, j ≤ r → sourceCtmcRunBoundary (sourceCtmcExtendRunCounts m) j = u j := by
      intro j
      induction j with
      | zero => simp [u]
      | succ j ih =>
        intro hj
        rw [sourceCtmcRunBoundary_succ,ih (by omega)]
        have hs := hstep j (by omega)
        simp only [sourceCtmcExtendRunCounts,dite_eq_left (show j < r by omega),m]
        omega
    apply mem_iUnion.mpr
    refine ⟨m,fun j hj => ?_⟩
    rw [hb j hj]
    refine ⟨hU j hj,?_⟩
    obtain ⟨v,hv,hx⟩ := hz j hj
    have huv : u j = v := WithTop.coe_injective ((hU j hj).symm.trans hv)
    simpa [huv] using hx
  · intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    exact sourceCtmcRunAtom_subset_finite_state x _ r hm

theorem sourceCtmc_run_count_atoms_disjoint {E : Type*} (x : ℕ → E) (r : ℕ) :
    Pairwise (Function.onFun Disjoint (fun m : Fin r → ℕ => sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)) := by
  intro m l hml
  change Disjoint (sourceCtmcRunAtom x (sourceCtmcExtendRunCounts m) r)
    (sourceCtmcRunAtom x (sourceCtmcExtendRunCounts l) r)
  rw [Set.disjoint_left]
  intro z hm hl
  apply hml
  funext j
  have hcurr : sourceCtmcRunBoundary (sourceCtmcExtendRunCounts m) j.val =
      sourceCtmcRunBoundary (sourceCtmcExtendRunCounts l) j.val :=
    WithTop.coe_injective ((hm j.val (by omega)).1.symm.trans (hl j.val (by omega)).1)
  have hnext : sourceCtmcRunBoundary (sourceCtmcExtendRunCounts m) (j.val+1) =
      sourceCtmcRunBoundary (sourceCtmcExtendRunCounts l) (j.val+1) :=
    WithTop.coe_injective ((hm (j.val+1) (by omega)).1.symm.trans (hl (j.val+1) (by omega)).1)
  simp only [sourceCtmcRunBoundary_succ,sourceCtmcExtendRunCounts,dite_eq_left j.isLt] at hnext
  rw [hcurr] at hnext
  change sourceCtmcRunBoundary (sourceCtmcExtendRunCounts l) j.val + (m j+1) =
    sourceCtmcRunBoundary (sourceCtmcExtendRunCounts l) j.val + (l j+1) at hnext
  omega

end ProSto.Poisson
