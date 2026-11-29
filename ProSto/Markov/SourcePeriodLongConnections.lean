import ProSto.Markov.PeriodSourceTheorem

/-! The two endpoint return loops and the connecting path in the same cyclic class. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem realKernelPower_product_le_composition (K : E → E → ℝ)
    (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1) (m n : ℕ) (x y z : E) :
    realKernelPower K m x y * realKernelPower K n y z ≤ realKernelPower K (m+n) x z := by
  obtain ⟨bounds,sums⟩ := realKernelPower_bounds_and_convolution_summable K hk hr
  apply (ENNReal.ofReal_le_ofReal_iff (bounds _ _ _).1).mp
  rw [ENNReal.ofReal_mul (bounds m x y).1]
  simp only [ofReal_realKernelPower_eq_countableKernelPower K hk sums, countableKernelPower_add]
  exact ENNReal.le_tsum (f := fun w => countableKernelPower (realKernelENN K) m x w *
    countableKernelPower (realKernelENN K) n w z) y

theorem source_period_two_loop_connection (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (hir : RealKernelIrreducible K) (z x y : E)
    (i : Fin (sourceKernelPeriod K z)) (hx : x ∈ sourcePeriodClass K hir z i)
    (hy : y ∈ sourcePeriodClass K hir z i) :
    let d := sourceKernelPeriod K z
    ∃ nx ny m : ℕ, (∀ n ≥ nx, 0 < realKernelPower K (n*d) x x) ∧
      (∀ n ≥ ny, 0 < realKernelPower K (n*d) y y) ∧
      0 < m ∧ 0 < realKernelPower K (m*d) x y ∧
      (∀ a ≥ nx, ∀ b ≥ ny,
        let prod := realKernelPower K (a*d) x x * realKernelPower K (m*d) x y *
          realKernelPower K (b*d) y y
        0 < prod ∧ prod ≤ realKernelPower K (a*d + m*d + b*d) x y) ∧
      ∀ n ≥ nx+ny+m, 0 < realKernelPower K (n*d) x y := by
  intro d
  obtain ⟨nx,rx⟩ := sourceKernelPeriod_eventual_returns K hk hr hir x
  obtain ⟨ny,ry⟩ := sourceKernelPeriod_eventual_returns K hk hr hir y
  rw [sourceKernelPeriod_eq K hk hr hir x z] at rx
  rw [sourceKernelPeriod_eq K hk hr hir y z] at ry
  change sourcePeriodIndex K hir z x=i at hx
  change sourcePeriodIndex K hir z y=i at hy
  obtain ⟨m,hm,hpos⟩ := (sourcePeriodSkeleton_communicates_iff K hk hr hir z x y).mpr (hx.trans hy.symm)
  rw [sourcePeriodSkeleton_eq K hk hr z, sourcePeriod_countable_power_mul] at hpos
  have conn : 0 < realKernelPower K (m*d) x y := by
    rw [Nat.mul_comm]
    exact (realKernelPower_pos_iff_countableKernelPower_pos K hk
      (realKernelPower_bounds_and_convolution_summable K hk hr).2 _ _ _).mpr hpos
  have path (a : ℕ) (ha : nx≤a) (b : ℕ) (hb : ny≤b) := calc
    realKernelPower K (a*d) x x * realKernelPower K (m*d) x y * realKernelPower K (b*d) y y
        ≤ realKernelPower K (a*d+m*d) x y * realKernelPower K (b*d) y y :=
          mul_le_mul_of_nonneg_right (realKernelPower_product_le_composition K hk hr _ _ x x y) (ry b hb).le
    _ ≤ _ := realKernelPower_product_le_composition K hk hr _ _ x y y
  refine ⟨nx,ny,m,rx,ry,hm,conn,fun a ha b hb => ⟨mul_pos (mul_pos (rx a ha) conn) (ry b hb),path a ha b hb⟩,?_⟩
  intro n hn
  have hb : ny ≤ n-(nx+m) := by omega
  have e : nx+m+(n-(nx+m))=n := by omega
  have h := (mul_pos (mul_pos (rx nx le_rfl) conn) (ry _ hb)).trans_le (path nx le_rfl _ hb)
  rwa [← Nat.add_mul, ← Nat.add_mul, e] at h

end ProSto.Markov
