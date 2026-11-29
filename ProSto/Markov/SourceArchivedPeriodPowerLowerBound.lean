import ProSto.Markov.SourceArchivedPeriodMinimumGap

/-! The archived minimum-gap proof's explicit lower bound for repeated return loops. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]
variable (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
include hk hr

private theorem repeated_loop_lower (z : E) (u j : ℕ) :
    (realKernelPower K u z z)^j ≤ realKernelPower K (j*u) z z := by
  induction j with
  | zero => simp [realKernelPower]
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right ih ((realKernelPower_bounds_and_convolution_summable K hk hr).1 u z z).1).trans
      (realKernelPower_product_le_composition K hk hr _ _ z z z)

theorem archived_period_square_threshold_display (hir : RealKernelIrreducible K) (z : E)
    {u v : ℕ} (hu : u ∈ PositiveRealReturnTime K z) (hv : v ∈ PositiveRealReturnTime K z)
    (huv : u<v) (gap : v-u = sourceKernelPeriod K z) :
    let d := sourceKernelPeriod K z
    ∀ n : ℕ, u^2 ≤ n*d →
      let q := (n*d)/u
      let r := (n*d)%u
      let m := r/d
      n*d=q*u+r ∧ r<u ∧ u≤q ∧ d∣u ∧ d∣r ∧ r=d*m ∧
      r=(v-u)*m ∧ m≤q ∧ n*d=(q-m)*u+m*v ∧
      0<(realKernelPower K u z z)^(q-m)*(realKernelPower K v z z)^m ∧
      (realKernelPower K u z z)^(q-m)*(realKernelPower K v z z)^m ≤ realKernelPower K (n*d) z z ∧
      n*d∈PositiveRealReturnTime K z := by
  intro d n threshold q r m
  have up := hu.1
  have dp : 0<d := sourceKernelPeriod_pos K hir z
  have decomp : n*d=q*u+r := (Nat.div_add_mod' _ _).symm
  have small : r<u := Nat.mod_lt _ up
  have big : u≤q := (Nat.le_div_iff_mul_le up).mpr (by simpa [sq] using threshold)
  have du : d∣u := (sourceKernelPeriod_gcd K hir z _).mpr dvd_rfl _ hu
  have dr : d∣r := by
    have h : d∣q*u+r := decomp ▸ dvd_mul_left _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right du q)).mp h
  have rem : r=d*m := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel dr).symm
  have mq : m≤q := (Nat.div_le_self r d).trans (small.le.trans big)
  have vu : v=u+d := by omega
  have comb : n*d=(q-m)*u+m*v := by
    rw [decomp,rem,vu]
    calc q*u+d*m = (q-m+m)*u+d*m := by rw [Nat.sub_add_cancel mq]
         _ = _ := by ring
  have pos := mul_pos (pow_pos hu.2 (q-m)) (pow_pos hv.2 m)
  have bound : (realKernelPower K u z z)^(q-m)*(realKernelPower K v z z)^m ≤ realKernelPower K (n*d) z z := by
    rw [comb]
    exact (mul_le_mul (repeated_loop_lower K hk hr z u (q-m)) (repeated_loop_lower K hk hr z v m)
      (pow_nonneg hv.2.le _) ((realKernelPower_bounds_and_convolution_summable K hk hr).1 _ _ _).1).trans
      (realKernelPower_product_le_composition K hk hr _ _ z z z)
  exact ⟨decomp,small,big,du,dr,rem,by rwa [gap],mq,comb,pos,bound,by nlinarith [up],pos.trans_le bound⟩

end ProSto.Markov
