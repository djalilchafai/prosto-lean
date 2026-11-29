import ProSto.Markov.FiniteSetPositiveHit

/-! `critrecpos`: actual successive visits to F and their natural stopping
fields. The kth return is located by counting the positive visits in the
observed finite prefix; no assumed sequence of stopping times is supplied. -/
open MeasureTheory Classical
noncomputable section
namespace ProSto.Markov

/-- Number of positive visits through time n, excluding the initial state. -/
def positiveSetVisitCount {E : Type*} (F : Set E) (ω : ℕ → E) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun i => ω (i+1)∈F)).card

@[simp] theorem positiveSetVisitCount_zero {E : Type*} (F : Set E) (ω : ℕ → E) :
    positiveSetVisitCount F ω 0=0 := by simp [positiveSetVisitCount]

theorem positiveSetVisitCount_succ {E : Type*} (F : Set E) (ω : ℕ → E) (n : ℕ) :
    positiveSetVisitCount F ω (n+1)=positiveSetVisitCount F ω n+
      if ω (n+1)∈F then 1 else 0 := by
  classical
  by_cases hf : ω (n+1)∈F <;>
    simp [positiveSetVisitCount,Finset.range_add_one,Finset.filter_insert,hf,Finset.mem_filter]

theorem positiveSetVisitCount_monotone {E : Type*} (F : Set E) (ω : ℕ → E) :
    Monotone (positiveSetVisitCount F ω) := by
  classical
  intro n m hnm
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hnm))

/-- The kth actual positive visit; k=0 is the initial time zero. -/
def actualSuccessiveSetReturn {E : Type*} (F : Set E) (k : ℕ) (ω : ℕ → E) : Option ℕ := by
  classical
  exact if h : ∃ n,k≤positiveSetVisitCount F ω n then some (Nat.find h) else none

/-- Infinity-preserving representation of the successive return times. -/
def actualSuccessiveSetReturnTime {E : Type*} (F : Set E) (k : ℕ) (ω : ℕ → E) : WithTop ℕ :=
  match actualSuccessiveSetReturn F k ω with
  | none => ⊤
  | some t => t

@[simp] theorem actualSuccessiveSetReturn_zero {E : Type*} (F : Set E) (ω : ℕ → E) :
    actualSuccessiveSetReturn F 0 ω=some 0 := by
  classical
  simp [actualSuccessiveSetReturn]

theorem actualSuccessiveSetReturnTime_le_iff {E : Type*} (F : Set E)
    (k n : ℕ) (ω : ℕ → E) :
    actualSuccessiveSetReturnTime F k ω≤(n : WithTop ℕ) ↔ k≤positiveSetVisitCount F ω n := by
  classical
  unfold actualSuccessiveSetReturnTime actualSuccessiveSetReturn
  split_ifs with h
  · change (Nat.find h : WithTop ℕ)≤(n : WithTop ℕ) ↔ _
    constructor
    · intro hn
      exact (Nat.find_spec h).trans (positiveSetVisitCount_monotone F ω (WithTop.coe_le_coe.mp hn))
    · intro hn
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h hn)
  · have hn : ¬k≤positiveSetVisitCount F ω n := fun hn => h ⟨n,hn⟩
    simp [hn]

/-- Finite-return paths have exactly k visits at the kth return. -/
theorem actualSuccessiveSetReturn_spec {E : Type*} (F : Set E)
    (k t : ℕ) (ω : ℕ → E) (ht : actualSuccessiveSetReturn F k ω=some t) :
    k≤positiveSetVisitCount F ω t ∧ ∀ n,n<t → positiveSetVisitCount F ω n<k := by
  classical
  unfold actualSuccessiveSetReturn at ht
  split_ifs at ht with h
  · have he : Nat.find h=t := Option.some.inj ht
    subst t
    exact ⟨Nat.find_spec h,fun n hn => lt_of_not_ge (Nat.find_min h hn)⟩

/-- A noninitial finite return is strictly positive and really ends in F. -/
theorem actualSuccessiveSetReturn_endpoint {E : Type*} (F : Set E)
    (k t : ℕ) (ω : ℕ → E) (hk : 0<k)
    (ht : actualSuccessiveSetReturn F k ω=some t) :
    0<t ∧ ω t∈F ∧ positiveSetVisitCount F ω t=k := by
  classical
  have hs := actualSuccessiveSetReturn_spec F k t ω ht
  cases t with
  | zero => simp at hs; omega
  | succ t =>
    have hm := hs.2 t (by omega)
    have he := positiveSetVisitCount_succ F ω t
    by_cases hf : ω (t+1)∈F
    · simp only [ite_eq_left hf] at he
      exact ⟨by omega,hf,by omega⟩
    · simp only [ite_eq_right hf] at he
      omega

/-- Counts split exactly at a deterministic path shift. -/
theorem positiveSetVisitCount_add {E : Type*} (F : Set E) (ω : ℕ → E) (t n : ℕ) :
    positiveSetVisitCount F ω (t+n)=positiveSetVisitCount F ω t+
      positiveSetVisitCount F (fun i => ω (t+i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,positiveSetVisitCount_succ,ih,positiveSetVisitCount_succ]
    simp only [Nat.add_assoc]

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Every actual successive return is a stopping time of the observed natural filtration. -/
theorem actualSuccessiveSetReturnTime_isStoppingTime (F : Set E) (k : ℕ) :
    IsStoppingTime (constructCmNaturalPathFiltration (E := E)) (actualSuccessiveSetReturnTime F k) := by
  classical
  intro n
  change MeasurableSet[MeasurableSpace.comap
    (ProSto.Poisson.nonExplosionPathPrefixE n) MeasurableSpace.pi]
      {ω : ℕ → E | actualSuccessiveSetReturnTime F k ω≤(n : WithTop ℕ)}
  rw [MeasurableSpace.measurableSet_comap]
  let C : Set (Fin (n+1) → E) := {a | k≤
    ((Finset.range n).filter (fun i => if h : i<n then a ⟨i+1,by omega⟩∈F else False)).card}
  refine ⟨C,(Set.to_countable C).measurableSet,?_⟩
  ext ω
  change (k≤((Finset.range n).filter (fun i => if h : i<n then
    ProSto.Poisson.nonExplosionPathPrefixE n ω ⟨i+1,by omega⟩∈F else False)).card) ↔
    actualSuccessiveSetReturnTime F k ω≤(n : WithTop ℕ)
  rw [actualSuccessiveSetReturnTime_le_iff]
  have he : ((Finset.range n).filter (fun i => if h : i<n then
      ProSto.Poisson.nonExplosionPathPrefixE n ω ⟨i+1,by omega⟩∈F else False))=
      ((Finset.range n).filter (fun i => ω (i+1)∈F)) := by
    apply Finset.filter_congr
    intro i hi
    simp only [Finset.mem_range.mp hi,dite_true]
    rfl
  rw [he]
  rfl

/-- The original event of not yet returning to x is in the exact stopped
past at each actual successive F return, including infinite-time paths. -/
theorem successiveSetReturn_before_pointHit_stopped_measurable (F : Set E) (k : ℕ) (x : E) :
    MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace]
      {ω : ℕ → E | actualSuccessiveSetReturnTime F k ω<actualPositiveHitTime x ω} := by
  have h := (actualPositiveHitTime_isStoppingTime x).measurableSet_stopping_time_le
    (actualSuccessiveSetReturnTime_isStoppingTime F k)
  convert h.compl using 1
  ext ω
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_le]


end ProSto.Markov
