import ProSto.Markov.SourceGreenGeneratorInverse

/-! A finite superharmonic majorant with a positive defect controls the
Green series at the defect state. -/
open Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E] [Countable E]

theorem finite_green_of_strict_superharmonic (K : E → E → ℝ≥0∞) (v : E → ℝ≥0∞)
    (hv : ∀ y, v y≠⊤) (h : ∀ y, (∑' z, K y z*v z) < v y) (x : E) :
    kernelGreenPotential K x x ≠ ⊤ := by
  let c := v x - ∑' z, K x z*v z
  have hc : 0<c := tsub_pos_of_lt (h x)
  let A (n : ℕ) (y : E) := ∑ k ∈ Finset.range n, countableKernelPower K k y x
  have leftPower (n : ℕ) (y : E) : (∑' z, K y z*countableKernelPower K n z x)=countableKernelPower K (n+1) y x := by
    have he := congrFun (congrFun (greenCountableKernelPower_add K 1 n) y) x
    simpa only [countableKernelComp,Nat.one_add, show countableKernelPower K 1=K from funext fun a => funext (countableKernelPower_one K a)] using he.symm
  have bound (n : ℕ) (y : E) : A n y*c ≤ v y := by
    induction n generalizing y with
    | zero => simp [A]
    | succ n ih =>
      have shift : A (n+1) y = (if y=x then 1 else 0) + ∑' z,K y z*A n z := by
        simp only [A,Finset.sum_range_succ']
        change (∑ k ∈ Finset.range n, countableKernelPower K (k+1) y x) + (if y=x then 1 else 0) = _
        rw [add_comm]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_congr rfl (fun k _ => (leftPower k y).symm)
      rw [shift,add_mul,←ENNReal.tsum_mul_right]
      have le : (∑' z,K y z*A n z*c) ≤ ∑' z,K y z*v z := by
        exact ENNReal.tsum_le_tsum (fun z => by rw [mul_assoc]; exact mul_le_mul_right (ih z) _)
      by_cases hy : y=x
      · subst y; simp only [ite_true,one_mul]
        exact (add_le_add_right le _).trans_eq (tsub_add_cancel_of_le (h x).le)
      · simpa only [hy,ite_false,zero_mul,zero_add] using le.trans (h y).le
  have hgreen : kernelGreenPotential K x x*c ≤ v x := by
    rw [kernelGreenPotential,ENNReal.tsum_eq_iSup_nat,ENNReal.iSup_mul]
    exact iSup_le (fun n => bound n x)
  intro bad
  rw [bad,ENNReal.top_mul hc.ne'] at hgreen
  exact hv x (top_le_iff.mp hgreen)

end ProSto.Markov
