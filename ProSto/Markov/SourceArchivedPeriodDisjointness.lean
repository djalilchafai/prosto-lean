import ProSto.Markov.SourceArchivedPeriodBridge

/-! The archived common-quotient proof of disjointness, including its two positive
returns and the least-gap contradiction. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]
variable (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y) (hr : ∀ x, ∑' y,K x y=1)
  (hir : RealKernelIrreducible K)
include hk hr hir

theorem archived_period_overlapping_classes_common_returns (z x : E)
    (i j : Fin (sourceKernelPeriod K z))
    (hi : ∃ a : ℕ, 0<realKernelPower K (a*sourceKernelPeriod K z+i.val) z x)
    (hj : ∃ a : ℕ, 0<realKernelPower K (a*sourceKernelPeriod K z+j.val) z x) :
    let d := sourceKernelPeriod K z
    ∃ m ∈ PositiveRealTransitionTime K x z, ∃ N : ℕ, (∀ n ≥ N,
      0<realKernelPower K (n*d+i.val) z x ∧ 0<realKernelPower K (n*d+j.val) z x ∧
      n*d+i.val+m∈PositiveRealReturnTime K z ∧ n*d+j.val+m∈PositiveRealReturnTime K z) ∧ i=j := by
  intro d
  obtain ⟨m,hm,hmpos⟩ := hir x z
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  obtain ⟨u,hu,v,hv,huv,hgap,_⟩ := archived_period_minimum_gap K hk hr hir z
  obtain ⟨T,loop⟩ := sourceKernelPeriod_eventual_returns K hk hr hir x
  rw [sourceKernelPeriod_eq K hk hr hir x z] at loop
  have extend (a i : ℕ) (h : 0<realKernelPower K (a*d+i) z x)
      (n : ℕ) (hn : T+a≤n) : 0<realKernelPower K (n*d+i) z x := by
    have hloop := loop (n-a) (by omega)
    have hp := sourcePeriod_compose_positive K hk hr h hloop
    have eq : a*d+i+(n-a)*d=n*d+i := by
      calc a*d+i+(n-a)*d = (n-a+a)*d+i := by rw [Nat.add_mul];omega
           _ = n*d+i := by rw [Nat.sub_add_cancel (by omega : a≤n)]
    rwa [eq] at hp
  let N := T+max a b
  have arrivals (n : ℕ) (hn : N≤n) :
      0<realKernelPower K (n*d+i.val) z x ∧ 0<realKernelPower K (n*d+j.val) z x :=
    ⟨extend a i ha n ((Nat.add_le_add_left (le_max_left a b) T).trans hn),
     extend b j hb n ((Nat.add_le_add_left (le_max_right a b) T).trans hn)⟩
  have loops (n : ℕ) (hn : N≤n) :
      n*d+i.val+m∈PositiveRealReturnTime K z ∧ n*d+j.val+m∈PositiveRealReturnTime K z :=
    ⟨⟨by omega,sourcePeriod_compose_positive K hk hr (arrivals n hn).1 hmpos⟩,
     ⟨by omega,sourcePeriod_compose_positive K hk hr (arrivals n hn).2 hmpos⟩⟩
  refine ⟨m,⟨hm,hmpos⟩,N,fun n hn => ⟨(arrivals n hn).1,(arrivals n hn).2,loops n hn⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,mingap,_,_⟩ := archived_period_minimum_gap K hk hr hir z
  obtain ⟨p,q⟩ := loops N le_rfl
  have ilt := i.isLt
  have jlt := j.isLt
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · have bound := mingap _ p _ q (by omega)
    omega
  · exact eq
  · have bound := mingap _ q _ p (by omega)
    omega

theorem archived_period_base_congruence (z : E) (m n i : ℕ)
    (hn : n∈PositiveRealReturnTime K z) :
    let d := sourceKernelPeriod K z
    (m*d+n+i)%d=i%d ∧ d∣n ∧ ∀ k ∈ PositiveRealReturnTime K z, d∣k := by
  intro d
  have divides (k : ℕ) (h : k∈PositiveRealReturnTime K z) : d∣k :=
    (sourceKernelPeriod_gcd K hir z _).mpr dvd_rfl _ h
  have h := Nat.mod_eq_zero_of_dvd (divides n hn)
  exact ⟨by simp [Nat.add_mod,h],divides n hn,divides⟩

end ProSto.Markov
