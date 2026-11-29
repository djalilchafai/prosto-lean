import ProSto.Markov.AbsorptionSourceFirstHit
import ProSto.Markov.FiniteSetSuccessiveReturnShift
import ProSto.Markov.MarkovGeneratorFullSourceTheorem
import Mathlib.Probability.Process.HittingTime

/-! First passage from time one, hitting from time zero, and first return
in `ch-markov.tex` lines 676–686, on the original sample space. -/

open MeasureTheory Set
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

private theorem eq_of_finite_levels {a b : WithTop ℕ}
    (h : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  apply le_antisymm
  · cases hb : b with
    | top => exact le_top
    | coe n => exact (h n).2 hb.le
  · cases ha : a with
    | top => exact le_top
    | coe n => exact (h n).1 ha.le

/-- The infimum is taken among extended natural times, so an empty set of
visits has infimum infinity. -/
theorem firstPassage_infimum (X : ℕ → Ω → E) (F : Set E) (a : ℕ) (ω : Ω) :
    hittingAfter X F a ω = sInf ((fun k : ℕ => (k : WithTop ℕ)) '' {k | a ≤ k ∧ X k ω ∈ F}) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨i, ⟨hi, hx⟩, rfl⟩
    exact hittingAfter_le_of_mem hi hx
  · cases ht : hittingAfter X F a ω with
    | top => exact le_top
    | coe n =>
      obtain ⟨i, ⟨hai, hin⟩, hx⟩ := hittingAfter_le_iff.mp ht.le
      have hi : (i : WithTop ℕ) ∈ ((fun k : ℕ => (k : WithTop ℕ)) '' {k | a ≤ k ∧ X k ω ∈ F}) := ⟨i, ⟨hai, hx⟩, rfl⟩
      exact (sInf_le hi).trans (WithTop.coe_le_coe.mpr hin)

private theorem positive_hit_le (w : ℕ → E) (F : Set E) (n : ℕ) :
    actualPositiveSetHitTime F w ≤ n ↔ ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ w j ∈ F := by
  have hs := actualFirstPositiveSetHit_spec F w
  cases ht : actualFirstPositiveSetHit F w with
  | none =>
    rw [ht] at hs
    constructor
    · intro h
      simp [actualPositiveSetHitTime, ht] at h
    · rintro ⟨j, hj, _, hx⟩
      exact (hs j hj hx).elim
  | some j =>
    rw [ht] at hs
    simp [actualPositiveSetHitTime, ht]
    constructor
    · intro hj
      exact ⟨j, hs.1, hj, hs.2.1⟩
    · rintro ⟨k, hk, hkn, hx⟩
      exact (le_of_not_gt (fun h => hs.2.2 k hk h hx)).trans hkn

/-- The two chapter time variables are the standard hitting times with lower
cutoffs zero and one. These identities are pointwise on the original path. -/
theorem firstPassage_standard_times (X : Ω → ℕ → E) (F : Set E) :
    (fun ω => sourcePathFirstHit F (X ω)) = hittingAfter (fun n ω => X ω n) F 0 ∧
    (fun ω => actualPositiveSetHitTime F (X ω)) = hittingAfter (fun n ω => X ω n) F 1 := by
  constructor
  · funext ω
    apply eq_of_finite_levels
    intro n
    rw [← not_lt, sourcePathFirstHit_survival, not_not]
    have hh := hittingAfter_le_iff (u := fun j ω => X ω j) (s := F) (n := 0) (ω := ω) (i := n)
    refine Iff.trans ?_ hh.symm
    simp [Set.mem_Icc]
  · funext ω
    apply eq_of_finite_levels
    intro n
    rw [positive_hit_le]
    have hh := hittingAfter_le_iff (u := fun j ω => X ω j) (s := F) (n := 1) (ω := ω) (i := n)
    exact (by simp [Set.mem_Icc, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] : _ ↔ _).trans hh.symm

/-- The literal two extended infima of the chapter. No countability or
probability assumption is needed to identify their values on a sample path. -/
theorem firstPassage_display (X : Ω → ℕ → E) (F : Set E) (ω : Ω) :
    actualPositiveSetHitTime F (X ω) =
      sInf ((fun i : ℕ => (i : WithTop ℕ)) '' {i | 1 ≤ i ∧ X ω i ∈ F}) ∧
    sourcePathFirstHit F (X ω) =
      sInf ((fun i : ℕ => (i : WithTop ℕ)) '' {i | 0 ≤ i ∧ X ω i ∈ F}) := by
  obtain ⟨h0, h1⟩ := firstPassage_standard_times X F
  exact ⟨(congrFun h1 ω).trans (firstPassage_infimum _ _ _ ω),
    (congrFun h0 ω).trans (firstPassage_infimum _ _ _ ω)⟩

/-- The range and ordering assertions, and both empty-set cases. -/
theorem firstPassage_order_and_infinity (w : ℕ → E) (F : Set E) :
    1 ≤ actualPositiveSetHitTime F w ∧ sourcePathFirstHit F w ≤ actualPositiveSetHitTime F w ∧
    (sourcePathFirstHit F w = ⊤ ↔ ∀ n, w n ∉ F) ∧
    (actualPositiveSetHitTime F w = ⊤ ↔ ∀ n, 0 < n → w n ∉ F) := by
  obtain ⟨hz, ho⟩ := firstPassage_standard_times (fun _ : Unit => w) F
  have h0 := congrFun hz ()
  have h1 := congrFun ho ()
  change sourcePathFirstHit F w = _ at h0
  change actualPositiveSetHitTime F w = _ at h1
  rw [h0, h1]
  exact ⟨le_hittingAfter _, hittingAfter_apply_mono _ _ _ (Nat.zero_le 1),
    by simp [hittingAfter_eq_top_iff], hittingAfter_eq_top_iff⟩

/-- Away from F the two first visits agree, including if both are infinite. -/
theorem firstPassage_eq_outside (w : ℕ → E) (F : Set E) (h0 : w 0 ∉ F) :
    sourcePathFirstHit F w = actualPositiveSetHitTime F w := by
  apply eq_of_finite_levels
  intro n
  rw [← not_lt, sourcePathFirstHit_survival, not_not, positive_hit_le]
  constructor
  · rintro ⟨i, hin, hx⟩
    have hi : 0 < i := Nat.pos_of_ne_zero (fun he => h0 (he ▸ hx))
    exact ⟨i, hi, hin, hx⟩
  · rintro ⟨i, _, hin, hx⟩
    exact ⟨i, hin, hx⟩

/-- On a path starting in F the hitting time is zero, while the strictly
positive passage equals the first subsequent return epoch. Its finite values
are precisely visits with no intervening positive visit to F. -/
theorem firstPassage_return_inside (w : ℕ → E) (F : Set E) (h0 : w 0 ∈ F) :
    sourcePathFirstHit F w = 0 ∧ actualPositiveSetHitTime F w = actualSuccessiveSetReturnTime F 1 w ∧
    (∀ n : ℕ, actualPositiveSetHitTime F w = n ↔
      0 < n ∧ w n ∈ F ∧ ∀ i, 0 < i → i < n → w i ∉ F) := by
  have hstep := actualSuccessiveSetReturn_step F 0 0 w (actualSuccessiveSetReturn_zero F w)
  have hr : actualSuccessiveSetReturn F 1 w = actualFirstPositiveSetHit F w := by simpa using hstep
  refine ⟨(sourcePathFirstHit_eq_coe_iff F w 0).2 ⟨h0, by simp⟩, ?_, ?_⟩
  · unfold actualSuccessiveSetReturnTime
    rw [hr]
    rfl
  · intro n
    rw [← actualFirstPositiveSetHit_eq_some_iff]
    cases ht : actualFirstPositiveSetHit F w <;> simp [actualPositiveSetHitTime, ht]

/-- Both times are stopping times for the actual natural filtration on the
source sample space. In particular both are measurable random variables. -/
theorem firstPassage_natural_stopping_times [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (F : Set E) :
    IsStoppingTime (sourceMarkovProcessFiltration S) (fun ω => sourcePathFirstHit F (S.trajectory ω)) ∧
    IsStoppingTime (sourceMarkovProcessFiltration S) (fun ω => actualPositiveSetHitTime F (S.trajectory ω)) := by
  have ha : Adapted (sourceMarkovProcessFiltration S) (fun n ω => S.trajectory ω n) :=
    sourceMarkovProcess_coordinate_adapted S
  obtain ⟨h0, h1⟩ := firstPassage_standard_times S.trajectory F
  rw [h0, h1]
  exact ⟨ha.isStoppingTime_hittingAfter (Set.to_countable F).measurableSet,
    ha.isStoppingTime_hittingAfter (Set.to_countable F).measurableSet⟩

/-- Combined original-space assertion for an arbitrary subset of the countable
state space, with the natural filtration and ordinary random variables. -/
theorem source_firstPassage_and_return [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (F : Set E) :
    let T := fun ω => sourcePathFirstHit F (S.trajectory ω)
    let Tstar := fun ω => actualPositiveSetHitTime F (S.trajectory ω)
    IsStoppingTime (sourceMarkovProcessFiltration S) T ∧ IsStoppingTime (sourceMarkovProcessFiltration S) Tstar ∧
    Measurable T ∧ Measurable Tstar ∧
    (∀ ω, 1 ≤ Tstar ω ∧ T ω ≤ Tstar ω) ∧
    (∀ ω, S.trajectory ω 0 ∉ F → T ω = Tstar ω) ∧
    (∀ ω, S.trajectory ω 0 ∈ F → T ω = 0 ∧ Tstar ω = actualSuccessiveSetReturnTime F 1 (S.trajectory ω)) := by
  obtain ⟨h0, h1⟩ := firstPassage_natural_stopping_times S F
  refine ⟨h0, h1, h0.measurable', h1.measurable', ?_, ?_, ?_⟩
  · intro ω
    have h := firstPassage_order_and_infinity (S.trajectory ω) F
    exact ⟨h.1, h.2.1⟩
  · exact fun ω => firstPassage_eq_outside (S.trajectory ω) F
  · intro ω hω
    have h := firstPassage_return_inside (S.trajectory ω) F hω
    exact ⟨h.1, h.2.1⟩

end ProSto.Markov
