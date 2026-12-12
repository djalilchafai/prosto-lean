import ProSto.Brownian.SimpleWalkFirstHitReflection

/-! D17: counting the actual reflected finite words yields the atom-corrected
maximum formula. This does not assume a target reflection law. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian.SimpleWalkReflection

def wordLaw (n : ℕ) : Measure (Word n) := Measure.uniformOfFinset Finset.univ
instance wordLaw_probability (n : ℕ) : IsProbabilityMeasure (wordLaw n) := by
  constructor
  classical
  rw [wordLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

theorem range_nonempty (n : ℕ) : (Finset.range (n+1)).Nonempty := ⟨0,by simp⟩

def maximum {n : ℕ} (w : Word n) : ℤ :=
  (Finset.range (n+1)).sup' (range_nonempty n) (position w)

theorem wordLaw_apply (n : ℕ) (S : Set (Word n)) :
    wordLaw n S=Fintype.card S/(Fintype.card (Word n) : ℝ≥0∞) := by
  classical
  rw [wordLaw, Measure.uniformOfFinset_apply, Finset.card_univ]
  congr 2
  exact (Fintype.card_subtype (· ∈ S)).symm.trans (Fintype.card_congr (Equiv.refl _))

theorem wordLaw_below_above (n : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    wordLaw n {w | Below w a}=wordLaw n {w | Above w a} := by
  classical
  rw [wordLaw_apply,wordLaw_apply]
  have hc : Fintype.card ({w : Word n | Below w a} : Set (Word n))=
      Fintype.card ({w : Word n | Above w a} : Set (Word n)) :=
    Fintype.card_congr (belowEquivAbove (n := n) a ha)
  exact congrArg (fun k : ℕ => (k : ℝ≥0∞)/(Fintype.card (Word n) : ℝ≥0∞)) hc

theorem maximum_ge_iff_hit {n : ℕ} (w : Word n) (a : ℤ) (ha : 0 ≤ a) :
    a ≤ maximum w ↔ Hit w a := by
  unfold maximum
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨k,hk,hval⟩
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    obtain ⟨j,hjk,he⟩ := hit_of_terminal_ge w a ha k hkn hval
    exact ⟨j,hjk.trans hkn,he⟩
  · rintro ⟨k,hk,he⟩
    exact ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),he.symm.le⟩

theorem wordLaw_reflection (n : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    wordLaw n {w | a ≤ maximum w}=
      wordLaw n {w | a ≤ position w n}+wordLaw n {w | a<position w n} := by
  have he : {w : Word n | a ≤ maximum w}=
      {w | Below w a}∪{w | a ≤ position w n} := by
    ext w
    constructor
    · intro h
      have hh := (maximum_ge_iff_hit w a ha).mp h
      by_cases ht : a ≤ position w n
      · exact Or.inr ht
      · exact Or.inl ⟨hh,lt_of_not_ge ht⟩
    · rintro (h | h)
      · exact (maximum_ge_iff_hit w a ha).mpr h.1
      · exact (maximum_ge_iff_hit w a ha).mpr (hit_of_terminal_ge w a ha n le_rfl h)
  have hd : Disjoint {w : Word n | Below w a} {w | a ≤ position w n} := by
    apply disjoint_left.mpr
    intro w hw ht
    have hlt : position w n<a := hw.2
    exact not_lt_of_ge ht hlt
  calc
    wordLaw n {w | a ≤ maximum w}=
        wordLaw n ({w | Below w a}∪{w | a ≤ position w n}) := congrArg (wordLaw n) he
    _=wordLaw n {w | Below w a}+wordLaw n {w | a ≤ position w n} :=
      measure_union hd MeasurableSet.of_discrete
    _=wordLaw n {w | a ≤ position w n}+wordLaw n {w | a<position w n} := by
      rw [wordLaw_below_above n a ha]
      exact add_comm _ _
end ProSto.Brownian.SimpleWalkReflection
