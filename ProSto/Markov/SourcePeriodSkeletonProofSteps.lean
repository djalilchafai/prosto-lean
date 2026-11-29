import ProSto.Markov.SourceLeastTransitionResidue
import ProSto.Markov.SourcePeriodLongConnections

/-! Witnesses and Chapman–Kolmogorov inequalities for the cyclic partition. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]
variable (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
  (hir : RealKernelIrreducible K)
include hk hr

private theorem incoming_residue (x y : E) {n : ℕ} (hn : n ∈ PositiveRealTransitionTime K x y) :
    n % sourceKernelPeriod K x = (sourcePeriodIndex K hir x y).val := by
  obtain ⟨hm,hs,hp⟩ := sourcePositiveReturnEnumeration_spec K hir x
  exact positiveTransitionTime_remainder_eq_residueIndex K hk hr hir x y _ hp hm hs hn

theorem source_period_class_iff_incoming (x y : E) (i : Fin (sourceKernelPeriod K x)) :
    y ∈ sourcePeriodClass K hir x i ↔ ∃ n ∈ PositiveRealTransitionTime K x y,
      n % sourceKernelPeriod K x = i.val := by
  constructor
  · intro h
    obtain ⟨n,hn,hp⟩ := hir x y
    exact ⟨n,⟨hn,hp⟩,(incoming_residue K hk hr hir x y ⟨hn,hp⟩).trans (congrArg Fin.val h)⟩
  · rintro ⟨n,hn,hi⟩
    exact Fin.ext ((incoming_residue K hk hr hir x y hn).symm.trans hi)

theorem source_period_same_class_path_witnesses (x y z : E) (i : Fin (sourceKernelPeriod K x))
    (hy : y ∈ sourcePeriodClass K hir x i) (hz : z ∈ sourcePeriodClass K hir x i)
    {n m : ℕ} (hn : n ∈ PositiveRealTransitionTime K x y) (hm : m ∈ PositiveRealTransitionTime K x z) :
    let d := sourceKernelPeriod K x
    ∃ ell ∈ PositiveRealTransitionTime K z x, m+ell ∈ PositiveRealReturnTime K x ∧
      d∣m+ell ∧ d∣ell+n ∧ 0 < realKernelPower K ell z x * realKernelPower K n x y ∧
      realKernelPower K ell z x * realKernelPower K n x y ≤ realKernelPower K (ell+n) z y ∧
      ∃ q : ℕ, 0<q ∧ ell+n=d*q ∧
        0<countableKernelPower (sourcePeriodSkeleton K x) q z y := by
  intro d
  obtain ⟨ell,hl,hp⟩ := hir z x
  have ret : m+ell ∈ PositiveRealReturnTime K x :=
    ⟨by omega,sourcePeriod_compose_positive K hk hr hm.2 hp⟩
  have dvd := (sourceKernelPeriod_gcd K hir x _).mpr dvd_rfl _ ret
  have same : Nat.ModEq d n m := ((incoming_residue K hk hr hir x y hn).trans
    (congrArg Fin.val hy)).trans (((incoming_residue K hk hr hir x z hm).trans (congrArg Fin.val hz)).symm)
  have dvd' : d∣ell+n := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    calc (ell+n)%d = (ell+m)%d := same.add_left ell
         _ = (m+ell)%d := by rw [Nat.add_comm ell m]
         _ = 0 := Nat.mod_eq_zero_of_dvd dvd
  obtain ⟨q,eq⟩ := dvd'
  have qp : 0<q := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
  have low := realKernelPower_product_le_composition K hk hr ell n z x y
  refine ⟨ell,⟨hl,hp⟩,ret,dvd,⟨q,eq⟩,mul_pos hp hn.2,low,q,qp,eq,?_⟩
  rw [sourcePeriodSkeleton_eq K hk hr x,sourcePeriod_countable_power_mul,←eq]
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2 _ _ _).mp ((mul_pos hp hn.2).trans_le low)

theorem source_period_skeleton_incoming_preserves_class (x y z : E)
    (i j : Fin (sourceKernelPeriod K x)) (hy : y∈sourcePeriodClass K hir x i)
    (hz : z∈sourcePeriodClass K hir x j) {q : ℕ} (hq : 0<q)
    (hpos : 0<countableKernelPower (sourcePeriodSkeleton K x) q y z) :
    let d := sourceKernelPeriod K x
    0<realKernelPower K (d*q) y z ∧ (∀ m ∈ PositiveRealTransitionTime K x y,
      0 < realKernelPower K m x y * realKernelPower K (d*q) y z ∧
      realKernelPower K m x y * realKernelPower K (d*q) y z ≤ realKernelPower K (m+d*q) x z ∧
      m+d*q∈PositiveRealTransitionTime K x z ∧ (m+d*q)%d=j.val ∧ m%d=j.val) ∧ i=j := by
  intro d
  rw [sourcePeriodSkeleton_eq K hk hr x,sourcePeriod_countable_power_mul] at hpos
  have real := (realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2 _ _ _).mpr hpos
  have detail (m : ℕ) (hm : m∈PositiveRealTransitionTime K x y) := by
    have low := realKernelPower_product_le_composition K hk hr m (d*q) x y z
    have p := mul_pos hm.2 real
    have transit : m+d*q∈PositiveRealTransitionTime K x z := ⟨by have := hm.1;omega,p.trans_le low⟩
    have e := (incoming_residue K hk hr hir x z transit).trans (congrArg Fin.val hz)
    have ej : m%d=j.val := by simpa [d] using e
    exact And.intro p (And.intro low (And.intro transit (And.intro e ej)))
  obtain ⟨m,hm,ep⟩ := (source_period_class_iff_incoming K hk hr hir x y i).mp hy
  exact ⟨real,detail,Fin.ext (ep.symm.trans (detail m hm).2.2.2.2)⟩

theorem source_period_class_successor_edge (x y z : E) (i : Fin (sourceKernelPeriod K x))
    (hy : y∈sourcePeriodClass K hir x i) (edge : 0<K y z)
    {n : ℕ} (hn : n∈PositiveRealTransitionTime K x y) :
    let d := sourceKernelPeriod K x
    0 < realKernelPower K n x y*K y z ∧
    realKernelPower K n x y*K y z ≤ realKernelPower K (n+1) x z ∧
    n+1∈PositiveRealTransitionTime K x z ∧ (n+1)%d=(i.val+1)%d ∧
    z∈sourcePeriodClass K hir x (sourcePeriodNext K hir x i) := by
  intro d
  have low := realKernelPower_product_le_composition K hk hr n 1 x y z
  have one : realKernelPower K 1 y z=K y z := by simp [realKernelPower,realKernelComp]
  rw [one] at low
  have e := (incoming_residue K hk hr hir x y hn).trans (congrArg Fin.val hy)
  have eq : (n+1)%d=(i.val+1)%d := by rw [← e]; exact (Nat.mod_add_mod n d 1).symm
  have transit : n+1∈PositiveRealTransitionTime K x z :=
    ⟨Nat.succ_pos n,(mul_pos hn.2 edge).trans_le low⟩
  exact ⟨mul_pos hn.2 edge,low,transit,eq,Fin.ext ((incoming_residue K hk hr hir x z transit).symm.trans eq)⟩

theorem source_period_fibers_are_skeleton_classes (x : E) :
    (∀ i, (sourcePeriodClass K hir x i).Nonempty) ∧
    ∀ (i : Fin (sourceKernelPeriod K x)) (y : E), y∈sourcePeriodClass K hir x i →
      sourcePeriodClass K hir x i = {z | (sourcePeriodCommunicationSetoid K hk hr hir x).r y z} := by
  refine ⟨sourcePeriodClass_nonempty K hk hr hir x,?_⟩
  intro i y hy
  change sourcePeriodIndex K hir x y=i at hy
  ext z
  constructor
  · intro hz
    change sourcePeriodIndex K hir x z=i at hz
    exact ⟨(sourcePeriodSkeleton_communicates_iff K hk hr hir x y z).mpr (hy.trans hz.symm),
      (sourcePeriodSkeleton_communicates_iff K hk hr hir x z y).mpr (hz.trans hy.symm)⟩
  · intro h
    exact ((sourcePeriodSkeleton_communicates_iff K hk hr hir x y z).mp h.1).symm.trans hy

end ProSto.Markov
