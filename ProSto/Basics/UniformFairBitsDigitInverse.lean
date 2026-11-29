import ProSto.Basics.UniformFairBitsValueLaw

/-! Greedy binary digits invert the series outside the actual null ambiguity
set. Endpoint and dyadic cases are not replaced by a raw bijection claim. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

theorem uniformBinaryDigits_split_zero (b : Fin 2) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    uniformBinaryDigits ((((b:ℕ):ℝ)+x)/2) 0=b := by
  apply Fin.ext
  change ⌊((((b:ℕ):ℝ)+x)/2)*(2:ℝ)^(0+1)⌋₊ % 2=b.val
  have he : ((((b:ℕ):ℝ)+x)/2)*(2:ℝ)^(0+1)=((b:ℕ):ℝ)+x := by norm_num
  have hf : ⌊((b:ℕ):ℝ)+x⌋₊=b.val := by
    apply (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hx.1)).mpr
    constructor
    · linarith [hx.1]
    · push_cast
      linarith [hx.2]
  rw [he,hf,Nat.mod_eq_of_lt b.isLt]

theorem uniformBinaryDigits_split_succ (b : Fin 2) (x : ℝ) (hx : 0≤x) (n : ℕ) :
    uniformBinaryDigits ((((b:ℕ):ℝ)+x)/2) (n+1)=uniformBinaryDigits x n := by
  apply Fin.ext
  change ⌊((((b:ℕ):ℝ)+x)/2)*(2:ℝ)^((n+1)+1)⌋₊ % 2=
    ⌊x*(2:ℝ)^(n+1)⌋₊ % 2
  have he : ((((b:ℕ):ℝ)+x)/2)*(2:ℝ)^((n+1)+1)=
      x*(2:ℝ)^(n+1)+((b.val*2^(n+1):ℕ):ℝ) := by
    push_cast
    rw [pow_succ (2:ℝ) (n+1)]
    ring
  rw [he,Nat.floor_add_natCast (mul_nonneg hx (by positivity))]
  simp [Nat.add_mod,Nat.mul_mod,pow_succ]

def fairBitsDrop (n : ℕ) (ω : FairBitSequence) : FairBitSequence := fun k => ω (k+n)

theorem fairBitsDrop_measurable (n : ℕ) : Measurable (fairBitsDrop n) := by
  apply Measurable.of_eval
  intro k
  exact measurable_pi_apply (k+n)

theorem fairBitsDrop_identDistrib (n : ℕ) :
    IdentDistrib (fairBitsDrop n) id fairBitSequenceLaw fairBitSequenceLaw := by
  apply IdentDistrib.pi
  · intro k
    exact (fairBitSequenceLaw_coordinate (k+n)).identDistrib (fairBitSequenceLaw_coordinate k)
  · exact fairBitSequenceLaw_independent.precomp (g:=fun k : ℕ => k+n)
      (fun _ _ h => Nat.add_right_cancel h)
  · exact fairBitSequenceLaw_independent

theorem fairBits_digits_value_of_tail_lt_one (ω : FairBitSequence)
    (hω : ∀ n : ℕ, fairBitsValue (fairBitsDrop n ω)<1) :
    uniformBinaryDigits (fairBitsValue ω)=ω := by
  funext n
  induction n generalizing ω with
  | zero =>
    have he : fairBitsValue ω=(((ω 0:ℕ):ℝ)+fairBitsValue (fairBitsTail ω))/2 := by
      rw [fairBitsValue_head_tail]
      ring
    rw [he]
    exact uniformBinaryDigits_split_zero _ _ ⟨(fairBitsValue_mem_unit _).1,hω 1⟩
  | succ n ih =>
    have he : fairBitsValue ω=(((ω 0:ℕ):ℝ)+fairBitsValue (fairBitsTail ω))/2 := by
      rw [fairBitsValue_head_tail]
      ring
    rw [he,uniformBinaryDigits_split_succ _ _ (fairBitsValue_mem_unit _).1]
    apply ih (fairBitsTail ω)
    intro k
    have heDrop : fairBitsDrop k (fairBitsTail ω)=fairBitsDrop (k+1) ω := by
      funext j
      simp [fairBitsDrop,fairBitsTail,Nat.add_assoc]
    rw [heDrop]
    exact hω (k+1)

theorem fairBits_digits_value_ae :
    (fun ω => uniformBinaryDigits (fairBitsValue ω)) =ᵐ[fairBitSequenceLaw] id := by
  have hn (n : ℕ) : ∀ᵐ ω ∂fairBitSequenceLaw, fairBitsValue (fairBitsDrop n ω)<1 := by
    have hvalue : HasLaw (fun ω => fairBitsValue (fairBitsDrop n ω)) uniformUnitLaw fairBitSequenceLaw :=
      ⟨(fairBitsValue_measurable.comp (fairBitsDrop_measurable n)).aemeasurable,
       (fairBitsDrop_identDistrib n |>.comp fairBitsValue_measurable).map_eq.trans
         fairBitsValue_has_uniform_law.map_eq⟩
    have hmass : fairBitSequenceLaw {ω | fairBitsValue (fairBitsDrop n ω)=1}=0 :=
      (hvalue.measure_eq (measurableSet_singleton (1:ℝ))).trans (uniformUnitLaw_singleton 1)
    have hne : ∀ᵐ ω ∂fairBitSequenceLaw, fairBitsValue (fairBitsDrop n ω)≠1 := by
      rw [ae_iff]
      simpa only [not_not] using hmass
    exact hne.mono (fun ω hω => lt_of_le_of_ne (fairBitsValue_mem_unit _).2 hω)
  exact (ae_all_iff.mpr hn).mono (fun ω hω => fairBits_digits_value_of_tail_lt_one ω hω)

theorem uniformBinaryDigits_has_fair_sequence_law :
    HasLaw uniformBinaryDigits fairBitSequenceLaw uniformUnitLaw := by
  refine ⟨uniformBinaryDigits_measurable.aemeasurable,?_⟩
  calc
    uniformUnitLaw.map uniformBinaryDigits =
        (fairBitSequenceLaw.map fairBitsValue).map uniformBinaryDigits := by
      rw [fairBitsValue_has_uniform_law.map_eq]
    _ = fairBitSequenceLaw.map (uniformBinaryDigits ∘ fairBitsValue) :=
      Measure.map_map uniformBinaryDigits_measurable fairBitsValue_measurable
    _ = fairBitSequenceLaw.map id := Measure.map_congr fairBits_digits_value_ae
    _ = fairBitSequenceLaw := Measure.map_id

end ProSto.Basics
