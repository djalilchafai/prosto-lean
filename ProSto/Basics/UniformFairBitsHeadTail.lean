import ProSto.Basics.UniformFairBitsModels
import Mathlib.Probability.IdentDistribIndep

/-! Actual independence of the first fair bit and the remaining infinite
sequence, and the binary expansion identity on every raw sequence. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Basics

def fairBitsTail (ω : FairBitSequence) : FairBitSequence := fun n => ω (n+1)

theorem fairBitsTail_measurable : Measurable fairBitsTail := by
  apply Measurable.of_eval
  intro n
  exact measurable_pi_apply (n+1)

theorem fairBitsTail_identDistrib : IdentDistrib fairBitsTail id fairBitSequenceLaw fairBitSequenceLaw := by
  apply IdentDistrib.pi
  · intro n
    exact (fairBitSequenceLaw_coordinate (n+1)).identDistrib (fairBitSequenceLaw_coordinate n)
  · exact fairBitSequenceLaw_independent.precomp (g:=fun n : ℕ => n+1) Nat.succ_injective
  · exact fairBitSequenceLaw_independent

theorem fairBits_head_tail_independent :
    IndepFun (fun ω : FairBitSequence => ω 0) fairBitsTail fairBitSequenceLaw := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {n | n≠0}
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro n hn hm
    have hn : n=0 := hn
    exact hm hn
  have hh := indep_iSup_of_disjoint
    (fun n : ℕ => (measurable_pi_apply n : Measurable (fun ω : FairBitSequence => ω n)).comap_le)
    fairBitSequenceLaw_independent hd
  have hhead : Measurable[⨆ n : ℕ, ⨆ (_ : n∈S),
      MeasurableSpace.comap (fun ω : FairBitSequence => ω n) inferInstance]
      (fun ω : FairBitSequence => ω 0) := by
    exact Measurable.of_comap_le (le_iSup_of_le 0 (le_iSup_of_le (by simp [S]) le_rfl))
  have htail : MeasurableSpace.comap fairBitsTail (inferInstance : MeasurableSpace FairBitSequence) ≤
      ⨆ n : ℕ, ⨆ (_ : n∈T), MeasurableSpace.comap (fun ω : FairBitSequence => ω n) inferInstance := by
    change MeasurableSpace.comap fairBitsTail (⨆ n : ℕ,
      MeasurableSpace.comap (fun ω : FairBitSequence => ω n) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro n
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (n+1) (le_iSup_of_le (by simp [T]) le_rfl)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hh hhead.comap_le) htail

theorem fairBitsValue_head_tail (ω : FairBitSequence) :
    fairBitsValue ω=((ω 0 : ℕ):ℝ)/2+fairBitsValue (fairBitsTail ω)/2 := by
  change Real.ofDigits ω=((ω 0 : ℕ):ℝ)/2+Real.ofDigits (fun n => ω (n+1))/2
  simpa [Real.ofDigitsTerm,Finset.sum_range_succ,
    div_eq_mul_inv,mul_comm] using Real.ofDigits_eq_sum_add_ofDigits ω 1

theorem fairBitsValue_tail_law :
    fairBitSequenceLaw.map (fun ω => fairBitsValue (fairBitsTail ω)) =
      fairBitSequenceLaw.map fairBitsValue :=
  (fairBitsTail_identDistrib.comp fairBitsValue_measurable).map_eq

theorem fairBits_head_value_joint_law :
    fairBitSequenceLaw.map (fun ω : FairBitSequence => (ω 0,fairBitsValue (fairBitsTail ω))) =
      fairBitLaw.prod (fairBitSequenceLaw.map fairBitsValue) := by
  have hi : IndepFun (fun ω : FairBitSequence => ω 0) (fun ω => fairBitsValue (fairBitsTail ω)) fairBitSequenceLaw :=
    fairBits_head_tail_independent.comp measurable_id fairBitsValue_measurable
  have he := hi.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (fairBitsValue_measurable.comp fairBitsTail_measurable).aemeasurable
  dsimp only [Function.comp_def] at he
  rw [he,(fairBitSequenceLaw_coordinate 0).map_eq,fairBitsValue_tail_law]

end ProSto.Basics
