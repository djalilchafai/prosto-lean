import ProSto.Martingales.SourceStoppedProcessPartition
import ProSto.Martingales.DoobStoppingFullSourceTheorem

/-! The two finite-horizon proofs and the bounded and UI limits in the source. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Martingales

theorem source_stopped_process_next_value_partition {Ω : Type*} (X : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess X T (n+1) ω =
      (∑ k ∈ Finset.range (n+1), {w | T w=(k:WithTop ℕ)}.indicator (X k) ω) +
        {w | ¬T w ≤ n}.indicator (X (n+1)) ω := by
  classical
  have path := source_stopped_process_path X T (n+1) ω
  by_cases h : T ω ≤ n
  · obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    have hkn : k ≤ n := by rw [← hk] at h; exact WithTop.coe_le_coe.mp h
    rw [path.2 k hk.symm (by omega)]
    simp only [indicator_apply,mem_ofPred_eq,not_not,h,ite_false,add_zero,← hk,Nat.cast_withTop,WithTop.coe_inj]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkn),hkn]
  · have hnext : ((n+1 : ℕ) : WithTop ℕ) ≤ T ω := by
      cases ht : T ω with
      | top => simp
      | coe k =>
        simp only [ht,Nat.cast_withTop,WithTop.coe_le_coe] at h ⊢
        omega
    rw [path.1 hnext]
    have hh (k : ℕ) (hk : k ∈ Finset.range (n+1)) : T ω ≠ k :=
      fun he => h (he ▸ WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    simp only [indicator_apply,mem_ofPred_eq,h,not_false_eq_true,ite_true]
    rw [Finset.sum_eq_zero (fun k hk => by simp [hh k hk]),zero_add]

theorem source_doob_stopping_bounded_proof {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F P) (T : Ω → WithTop ℕ) (hT : IsStoppingTime F T)
    (N : ℕ) (hb : ∀ᵐ ω ∂P, T ω ≤ N) :
    stoppedValue M T =ᵐ[P] stoppedProcess M T N ∧
    Integrable (stoppedProcess M T N) P ∧ Integrable (stoppedValue M T) P ∧
    (∫ ω, stoppedValue M T ω ∂P) = ∫ ω, stoppedProcess M T N ω ∂P ∧
    (∫ ω, stoppedProcess M T N ω ∂P) = ∫ ω, M 0 ω ∂P := by
  have he : stoppedValue M T =ᵐ[P] stoppedProcess M T N := by
    filter_upwards [hb] with ω hω using (stoppedProcess_eq_of_ge (u:=M) (i:=N) hω).symm
  have hf := ((doobStopping_full_source_theorem P F M T hT).1 hM).2.1 N
  exact ⟨he,hf.1,hf.1.congr he.symm,integral_congr_ae he,hf.2⟩

end ProSto.Martingales
