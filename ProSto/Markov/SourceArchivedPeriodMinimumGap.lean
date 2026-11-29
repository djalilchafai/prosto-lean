import ProSto.Markov.SourcePeriodEuclideanDivision
import ProSto.Markov.SourcePeriodSkeletonProofSteps

/-! The archived proof's least gap between positive returns and its residue
classes, allowing exponent zero in the defining search. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]
variable (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
  (hir : RealKernelIrreducible K)
include hk hr hir

theorem archived_period_minimum_gap (z : E) :
    let D := PositiveRealReturnTime K z
    let d := sourceKernelPeriod K z
    ∃ u ∈ D, ∃ v ∈ D, u<v ∧ v-u=d ∧
      (∀ a ∈ D, ∀ b ∈ D, a<b → d ≤ b-a) ∧
      (∀ n ∈ D, d∣n) ∧ (∀ k, (∀ n ∈ D, k∣n) → k∣u ∧ k∣v ∧ k∣v-u) := by
  intro D d
  obtain ⟨u,v,_,hum,hvm,hv,_,_,_⟩ := source_period_euclidean_division K hk hr hir z
  have hd := sourceKernelPeriod_pos K hir z
  have divides (n : ℕ) (hn : n∈D) : d∣n := (sourceKernelPeriod_gcd K hir z _).mpr dvd_rfl n hn
  refine ⟨u,hum,v,hvm,by omega,by omega,?_,divides,?_⟩
  · intro a ha b hb hlt
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (divides b hb) (divides a ha))
  · intro k hall
    exact ⟨hall u hum,hall v hvm,Nat.dvd_sub (hall v hvm) (hall u hum)⟩

private theorem base_residue_zero (z : E) : (sourcePeriodIndex K hir z z).val=0 := by
  let t := leastPositiveRealTransitionTime K hir z z
  have ht : t∈PositiveRealReturnTime K z := leastPositiveRealTransitionTime_mem K hir z z
  exact Nat.mod_eq_zero_of_dvd ((sourceKernelPeriod_gcd K hir z _).mpr dvd_rfl t ht)

theorem archived_period_class_definitions (z : E) :
    let d := sourceKernelPeriod K z
    let C := fun i : Fin d => {x : E | ∃ n : ℕ, 0<realKernelPower K (n*d+i.val) z x}
    (∀ i, C i=sourcePeriodClass K hir z i) ∧ (⋃ i, C i)=Set.univ ∧
    (∀ i j, i≠j → Disjoint (C i) (C j)) ∧
    (∀ i (x y : E) {n : ℕ}, x∈C i → 0<realKernelPower K n x y →
      ∃ m : ℕ, 0<realKernelPower K (m*d+i.val) z x ∧
        0<realKernelPower K (m*d+n+i.val) z y ∧ y∈C ⟨(i.val+n)%d,Nat.mod_lt _ (sourceKernelPeriod_pos K hir z)⟩) := by
  intro d C
  have eq (i : Fin d) : C i=sourcePeriodClass K hir z i := by
    ext x
    constructor
    · rintro ⟨n,hp⟩
      apply Fin.ext
      have he := sourcePeriodIndex_power K hk hr hir z hp
      rw [base_residue_zero K hk hr hir z,zero_add] at he
      simpa [d,Nat.mod_eq_of_lt i.isLt] using he
    · intro hx
      obtain ⟨n,hn,hm⟩ := (source_period_class_iff_incoming K hk hr hir z x i).mp hx
      refine ⟨n/d,?_⟩
      have he : n/d*d+i.val=n := by rw [←hm]; exact Nat.div_add_mod' n d
      rw [he]; exact hn.2
  refine ⟨eq,by simpa only [eq] using (sourcePeriodClasses_partition K hir z).2.1,
    fun i j hij => by rw [eq,eq]; exact (sourcePeriodClasses_partition K hir z).2.2 i j hij,?_⟩
  intro i x y n hx edge
  obtain ⟨m,hm⟩ := hx
  have hc := sourcePeriod_compose_positive K hk hr hm edge
  refine ⟨m,hm,by simpa [Nat.add_right_comm] using hc,?_⟩
  rw [eq]
  have idx : sourcePeriodIndex K hir z x=i := by
    change x∈sourcePeriodClass K hir z i
    rw [←eq]
    exact ⟨m,hm⟩
  exact Fin.ext (by simpa [idx] using sourcePeriodIndex_power K hk hr hir z edge)

end ProSto.Markov
