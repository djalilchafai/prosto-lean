import ProSto.Markov.SourceArchivedPeriodPowerLowerBound

/-! The two irreducible bridges via the base point and the middle return loop. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem archived_period_bridges_through_base (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) (hir : RealKernelIrreducible K) (z x y : E)
    (i : Fin (sourceKernelPeriod K z)) (hx : x∈sourcePeriodClass K hir z i)
    (hy : y∈sourcePeriodClass K hir z i)
    {u v : ℕ} (hu : u∈PositiveRealReturnTime K z) (hv : v∈PositiveRealReturnTime K z)
    (huv : u<v) (gap : v-u = sourceKernelPeriod K z) :
    let d := sourceKernelPeriod K z
    ∃ a ∈ PositiveRealTransitionTime K x z, ∃ b ∈ PositiveRealTransitionTime K z y,
      d∣a+b ∧ (∀ n : ℕ, u^2 ≤ n*d →
        let prod := realKernelPower K a x z * realKernelPower K (n*d) z z * realKernelPower K b z y
        n*d∈PositiveRealReturnTime K z ∧ 0<prod ∧ prod ≤ realKernelPower K (a+n*d+b) x y) ∧
      ∃ R, ∀ n ≥ R, 0<realKernelPower K (n*d) x y := by
  intro d
  obtain ⟨a,ha,ax⟩ := hir x z
  obtain ⟨b,hb,by'⟩ := hir z y
  have idx := sourcePeriodIndex_power K hk hr hir z (sourcePeriod_compose_positive K hk hr ax by')
  change sourcePeriodIndex K hir z x=i at hx
  change sourcePeriodIndex K hir z y=i at hy
  rw [hx,hy] at idx
  have same : Nat.ModEq d (i.val+(a+b)) (i.val+0) := by
    simpa [Nat.ModEq,d,Nat.mod_eq_of_lt i.isLt] using idx.symm
  have dvd : d∣a+b := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using same.add_left_cancel' i.val)
  have middle (n : ℕ) (hn : u^2 ≤ n*d) := (archived_period_square_threshold_display K hk hr hir z hu hv huv gap n hn).2.2.2.2.2.2.2.2.2.2.2
  have detail (n : ℕ) (hn : u^2≤n*d) :
      0<realKernelPower K a x z * realKernelPower K (n*d) z z * realKernelPower K b z y ∧
      realKernelPower K a x z * realKernelPower K (n*d) z z * realKernelPower K b z y ≤
        realKernelPower K (a+n*d+b) x y := by
    refine ⟨mul_pos (mul_pos ax (middle n hn).2) by',?_⟩
    exact (mul_le_mul_of_nonneg_right (realKernelPower_product_le_composition K hk hr a (n*d) x z z) by'.le).trans
      (realKernelPower_product_le_composition K hk hr (a+n*d) b x z y)
  refine ⟨a,⟨ha,ax⟩,b,⟨hb,by'⟩,dvd,fun n hn => ⟨middle n hn,detail n hn⟩,?_⟩
  obtain ⟨w,hw⟩ := dvd
  refine ⟨u^2+w,?_⟩
  intro n hn
  have hsub : u^2≤(n-w)*d := (by omega : u^2≤n-w).trans (Nat.le_mul_of_pos_right _ (sourceKernelPeriod_pos K hir z))
  have h := (detail (n-w) hsub).1.trans_le (detail (n-w) hsub).2
  have eq : a+(n-w)*d+b = n*d := by
    calc a+(n-w)*d+b = (n-w)*d+(a+b) := by omega
         _ = (n-w+w)*d := by rw [hw,Nat.add_mul,Nat.mul_comm d w]
         _ = n*d := by rw [Nat.sub_add_cancel (by omega : w≤n)]
  rwa [eq] at h

end ProSto.Markov
