import ProSto.Basics.UniformFairBitsRepresentationSource

/-! Explicit endpoint, dyadic and null-ambiguity qualifications. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

theorem uniformBinaryDigits_zero : uniformBinaryDigits 0=(fun _ => 0) := by
  funext n
  apply Fin.ext
  simp [uniformBinaryDigits,Real.digits]

theorem uniformBinaryDigits_one : uniformBinaryDigits 1=(fun _ => 0) := by
  funext n
  apply Fin.ext
  change ⌊(1:ℝ)*(2:ℝ)^(n+1)⌋₊ % 2=0
  have hp : (2:ℝ)^(n+1)=((2^(n+1):ℕ):ℝ) := by norm_cast
  rw [one_mul,hp,Nat.floor_natCast]
  simp [pow_succ,Nat.mul_mod]

theorem uniformBinaryDigits_value_at_one :
    fairBitsValue (uniformBinaryDigits 1)=0 := by rw [uniformBinaryDigits_one,fairBitsValue_zero]

theorem fairBits_digits_value_at_ones_ne :
    uniformBinaryDigits (fairBitsValue (fun _ => 1))≠(fun _ => 1) := by
  rw [fairBitsValue_one,uniformBinaryDigits_one]
  intro h
  have hh := congrFun h 0
  norm_num at hh

def binaryHalfTerminating : FairBitSequence := fun n => if n=0 then 1 else 0
def binaryHalfRepeating : FairBitSequence := fun n => if n=0 then 0 else 1

theorem binaryHalfTerminating_value : fairBitsValue binaryHalfTerminating=1/2 := by
  have ht : fairBitsTail binaryHalfTerminating=(fun _ => 0) := by
    funext n
    simp [fairBitsTail,binaryHalfTerminating]
  rw [fairBitsValue_head_tail,ht,fairBitsValue_zero]
  norm_num [binaryHalfTerminating]

theorem binaryHalfRepeating_value : fairBitsValue binaryHalfRepeating=1/2 := by
  have ht : fairBitsTail binaryHalfRepeating=(fun _ => 1) := by
    funext n
    simp [fairBitsTail,binaryHalfRepeating]
  rw [fairBitsValue_head_tail,ht,fairBitsValue_one]
  norm_num [binaryHalfRepeating]

theorem binaryHalf_codes_ne : binaryHalfTerminating≠binaryHalfRepeating := by
  intro h
  have hh := congrFun h 0
  norm_num [binaryHalfTerminating,binaryHalfRepeating] at hh

theorem uniformBinaryDigits_half : uniformBinaryDigits (1/2)=binaryHalfTerminating := by
  have htail (n : ℕ) : fairBitsValue (fairBitsDrop n binaryHalfTerminating)<1 := by
    cases n with
    | zero =>
      have he : fairBitsDrop 0 binaryHalfTerminating=binaryHalfTerminating := by
        funext k
        simp [fairBitsDrop]
      rw [he,binaryHalfTerminating_value]
      norm_num
    | succ n =>
      have he : fairBitsDrop (n+1) binaryHalfTerminating=(fun _ => 0) := by
        funext k
        simp [fairBitsDrop,binaryHalfTerminating,Nat.add_assoc]
      rw [he,fairBitsValue_zero]
      norm_num
  have he := fairBits_digits_value_of_tail_lt_one binaryHalfTerminating htail
  rwa [binaryHalfTerminating_value] at he

theorem fairBitsDrop_value_has_uniform_law (n : ℕ) :
    HasLaw (fun ω => fairBitsValue (fairBitsDrop n ω)) uniformUnitLaw fairBitSequenceLaw :=
  ⟨(fairBitsValue_measurable.comp (fairBitsDrop_measurable n)).aemeasurable,
    (fairBitsDrop_identDistrib n |>.comp fairBitsValue_measurable).map_eq.trans
      fairBitsValue_has_uniform_law.map_eq⟩

theorem fairBits_eventually_one_null :
    fairBitSequenceLaw {ω | ∃ n : ℕ, ∀ k : ℕ, ω (k+n)=1}=0 := by
  have hn (n : ℕ) : fairBitSequenceLaw {ω | ∀ k : ℕ, ω (k+n)=1}=0 := by
    have hzero : fairBitSequenceLaw {ω | fairBitsValue (fairBitsDrop n ω)=1}=0 :=
      ((fairBitsDrop_value_has_uniform_law n).measure_eq (measurableSet_singleton (1:ℝ))).trans
        (uniformUnitLaw_singleton 1)
    apply measure_mono_null _ hzero
    intro ω hω
    have he : fairBitsDrop n ω=(fun _ => 1) := funext hω
    change fairBitsValue (fairBitsDrop n ω)=1
    rw [he,fairBitsValue_one]
  have he : {ω : FairBitSequence | ∃ n : ℕ, ∀ k : ℕ, ω (k+n)=1}=
      ⋃ n : ℕ, {ω : FairBitSequence | ∀ k : ℕ, ω (k+n)=1} := by
    ext ω
    simp
  rw [he]
  exact measure_iUnion_null hn

def uniformNonnegativeDyadics : Set ℝ :=
  Set.range (fun p : ℕ × ℕ => (p.2:ℝ)/(2:ℝ)^p.1)

theorem uniformUnitLaw_dyadics_null : uniformUnitLaw uniformNonnegativeDyadics=0 := by
  let : NullSingletonClass uniformUnitLaw := ⟨uniformUnitLaw_singleton⟩
  exact (Set.countable_range _).measure_zero _

/- The closed-interval choice assigns 1 to the all-one sequence, and hence
recovers every point of [0,1] exactly, including the null endpoint. -/
def uniformClosedBinaryDigits (x : ℝ) : FairBitSequence :=
  if x=1 then (fun _ => 1) else uniformBinaryDigits x

theorem uniformClosedBinaryDigits_measurable : Measurable uniformClosedBinaryDigits := by
  unfold uniformClosedBinaryDigits
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_id measurable_const
  · exact measurable_const
  · exact uniformBinaryDigits_measurable

theorem uniformClosedBinaryDigits_ae : uniformClosedBinaryDigits =ᵐ[uniformUnitLaw] uniformBinaryDigits := by
  have hn : ∀ᵐ x ∂uniformUnitLaw, x≠1 := by
    rw [ae_iff]
    simpa using uniformUnitLaw_singleton 1
  exact hn.mono (fun x hx => by simp [uniformClosedBinaryDigits,hx])

theorem uniformClosedBinaryDigits_has_fair_sequence_law :
    HasLaw uniformClosedBinaryDigits fairBitSequenceLaw uniformUnitLaw :=
  ⟨uniformClosedBinaryDigits_measurable.aemeasurable,
    (Measure.map_congr uniformClosedBinaryDigits_ae).trans uniformBinaryDigits_has_fair_sequence_law.map_eq⟩

theorem fairBitsValue_uniformClosedBinaryDigits (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fairBitsValue (uniformClosedBinaryDigits x)=x := by
  by_cases he : x=1
  · simp [uniformClosedBinaryDigits,he,fairBitsValue_one]
  · rw [uniformClosedBinaryDigits,ite_eq_right he]
    exact fairBitsValue_uniformBinaryDigits x ⟨hx.1,lt_of_le_of_ne hx.2 he⟩

theorem uniformClosedBinaryDigits_zero : uniformClosedBinaryDigits 0=(fun _ => 0) := by
  simp [uniformClosedBinaryDigits,uniformBinaryDigits_zero]

theorem uniformClosedBinaryDigits_one : uniformClosedBinaryDigits 1=(fun _ => 1) := by
  simp [uniformClosedBinaryDigits]

end ProSto.Basics
