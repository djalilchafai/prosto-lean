import ProSto.Markov.PeriodSourceTheorem

/-! The source's minimum positive transition length and the common residue of all lengths. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem source_least_transition_residue_proof (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (x y : E) :
    let d := sourceKernelPeriod K x
    let t := leastPositiveRealTransitionTime K hir x y
    0<d ∧ t ∈ PositiveRealTransitionTime K x y ∧ (∀ n ∈ PositiveRealTransitionTime K x y, t≤n) ∧
    (sourcePeriodIndex K hir x y).val=t%d ∧
    ∃ m ∈ PositiveRealTransitionTime K y x, (m+t ∈ PositiveRealReturnTime K x ∧ d ∣ m+t) ∧
      ∀ n ∈ PositiveRealTransitionTime K x y, m+n ∈ PositiveRealReturnTime K x ∧
        d ∣ m+n ∧ Nat.ModEq d n t := by
  intro d t
  have ht := leastPositiveRealTransitionTime_mem K hir x y
  obtain ⟨m,hm,hback⟩ := hir y x
  have loop (n : ℕ) (hn : n ∈ PositiveRealTransitionTime K x y) :
      m+n ∈ PositiveRealReturnTime K x ∧ d ∣ m+n := by
    have ret : m+n ∈ PositiveRealReturnTime K x :=
      ⟨by omega,by rw [Nat.add_comm];exact sourcePeriod_compose_positive K hK hr hn.2 hback⟩
    exact ⟨ret,(sourceKernelPeriod_gcd K hir x _).mpr dvd_rfl _ ret⟩
  refine ⟨sourceKernelPeriod_pos K hir x,ht,fun _ hn => leastPositiveRealTransitionTime_minimal K hir _ _ hn,
    rfl,m,⟨hm,hback⟩,loop t ht,?_⟩
  intro n hn
  obtain ⟨ret,dv⟩ := loop n hn
  have eq : Nat.ModEq d (m+n) (m+t) := dv.modEq_zero_nat.trans (loop t ht).2.modEq_zero_nat.symm
  exact ⟨ret,dv,eq.add_left_cancel' m⟩

theorem source_residue_fiber_definitions (K : E → E → ℝ) (hir : RealKernelIrreducible K) (x : E) :
    (∀ i, sourcePeriodClass K hir x i =
      {y | leastPositiveRealTransitionTime K hir x y % sourceKernelPeriod K x = i.val}) ∧
    (∀ i j, i≠j → Disjoint (sourcePeriodClass K hir x i) (sourcePeriodClass K hir x j)) := by
  refine ⟨?_,(sourcePeriodClasses_partition K hir x).2.2⟩
  intro i
  ext y
  exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

end ProSto.Markov
