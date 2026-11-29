import ProSto.Markov.SourceModuloCyclePeriod
import ProSto.Markov.PeriodSourceTheorem

/-! Consecutive cyclic classes and the obstruction to two-way positive edges. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem source_period_directed_edges (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (z : E) :
    (∀ x, ∃! i, x ∈ sourcePeriodClass K hir z i) ∧
    (∀ x y, 0 < K x y → ∃ i, x ∈ sourcePeriodClass K hir z i ∧
      y ∈ sourcePeriodClass K hir z (sourcePeriodNext K hir z i)) ∧
    (2 < sourceKernelPeriod K z → ∀ x y, 0<K x y → ¬ 0<K y x) := by
  have one (x y : E) (h : 0<K x y) : 0<realKernelPower K 1 x y := by
    simpa [realKernelPower,realKernelComp] using h
  refine ⟨(sourcePeriodClasses_partition K hir z).1,?_,?_⟩
  · intro x y h
    exact ⟨sourcePeriodIndex K hir z x,rfl,Fin.ext (sourcePeriodIndex_power K hK hr hir z (one x y h))⟩
  · intro hd x y hxy hyx
    have ht : 2 ∈ PositiveRealReturnTime K x := ⟨by decide, sourcePeriod_compose_positive K hK hr
      (one x y hxy) (one y x hyx)⟩
    have dv := (sourceKernelPeriod_gcd K hir x _).mpr dvd_rfl 2 ht
    rw [sourceKernelPeriod_eq K hK hr hir x z] at dv
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hd) dv

theorem source_period_two_bidirectional_example :
    sourceKernelPeriod (fun x y : ZMod 2 => (moduloCycleMatrix 2 x y).toReal) 0=2 ∧
    (0 : ZMod 2) ≠ 1 ∧ 0 < moduloCycleMatrix 2 0 1 ∧ 0 < moduloCycleMatrix 2 1 0 := by
  refine ⟨(moduloCycle_exact_period 2 0).2,by decide,?_,?_⟩
  · simp [moduloCycleMatrix]
  · simp [moduloCycleMatrix,show (1:ZMod 2)+1=0 by decide]

end ProSto.Markov
