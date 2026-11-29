import ProSto.Markov.PeriodSourceCommunication
import Mathlib.Data.Nat.Factorization.Basic

/-! Divisibility of the two positive-return PGCDs by concatenating actual positive paths. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem period_return_time_notation (a b : ℕ) (K : E → E → ℝ) (x : E)
    (hx : (PositiveRealReturnTime K x).Nonempty) :
    (a ∣ b ↔ ∃ k, b=a*k) ∧ (∀ n, n ∈ PositiveRealReturnTime K x ↔ 0<n ∧ 0<realKernelPower K n x x) ∧
    ∀ c, (∀ n, n ∈ PositiveRealReturnTime K x → c ∣ n) ↔ c ∣ sourceKernelPeriod K x :=
  ⟨Iff.rfl,fun _ => Iff.rfl,sourceKernelPeriod_gcd_of_nonempty K x hx⟩

theorem period_comparison_positive_loops (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (x y : E) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : 0<realKernelPower K a x y) (hba : 0<realKernelPower K b y x) :
    (a+b ∈ PositiveRealReturnTime K x ∧ sourceKernelPeriod K x ∣ a+b) ∧
    (∀ m, m ∈ PositiveRealReturnTime K y →
      a+m+b ∈ PositiveRealReturnTime K x ∧ sourceKernelPeriod K x ∣ a+m+b ∧ sourceKernelPeriod K x ∣ m) ∧
    (∀ p : ℕ, Nat.Prime p → (sourceKernelPeriod K x).factorization p ≤ (sourceKernelPeriod K y).factorization p) ∧
    sourceKernelPeriod K x ∣ sourceKernelPeriod K y ∧ sourceKernelPeriod K y ∣ sourceKernelPeriod K x ∧
    sourceKernelPeriod K x=sourceKernelPeriod K y := by
  have retx : a+b ∈ PositiveRealReturnTime K x := ⟨by omega,sourcePeriod_compose_positive K hK hr hab hba⟩
  have rety : b+a ∈ PositiveRealReturnTime K y := ⟨by omega,sourcePeriod_compose_positive K hK hr hba hab⟩
  have gx := sourceKernelPeriod_gcd_of_nonempty K x ⟨_,retx⟩
  have gy := sourceKernelPeriod_gcd_of_nonempty K y ⟨_,rety⟩
  have dab := (gx _).mpr dvd_rfl (a+b) retx
  have loops (m : ℕ) (hm : m ∈ PositiveRealReturnTime K y) :
      a+m+b ∈ PositiveRealReturnTime K x ∧ sourceKernelPeriod K x ∣ a+m+b ∧ sourceKernelPeriod K x ∣ m := by
    have ret : a+m+b ∈ PositiveRealReturnTime K x :=
      ⟨by omega,sourcePeriod_compose_positive K hK hr (sourcePeriod_compose_positive K hK hr hab hm.2) hba⟩
    have dv := (gx _).mpr dvd_rfl (a+m+b) ret
    have dd := Nat.dvd_sub dv dab
    exact ⟨ret,dv,by simpa [show a+m+b-(a+b)=m by omega] using dd⟩
  have xy := (gy _).mp (fun n hn => (loops n hn).2.2)
  have hd := (gy _).mpr dvd_rfl (b+a) rety
  have hy : sourceKernelPeriod K y ≠ 0 := fun h => by simp [h] at hd;omega
  have hx : sourceKernelPeriod K x ≠ 0 := fun h => by simp [h] at dab;omega
  have factors := (Nat.factorization_prime_le_iff_dvd hx hy).mpr xy
  have ydiv := (sourceKernelPeriod_eq_of_communicates K hK hr x y ⟨a,ha,hab⟩ ⟨b,hb,hba⟩).symm.dvd
  exact ⟨⟨retx,dab⟩,loops,factors,xy,ydiv,Nat.dvd_antisymm xy ydiv⟩

theorem period_comparison_irreducible_and_local (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y, K x y=1) (x y : E) :
    (RealKernelIrreducible K → ∃ a b : ℕ, 0<a ∧ 0<b ∧ 0<realKernelPower K a x y ∧
      0<realKernelPower K b y x ∧ sourceKernelPeriod K x=sourceKernelPeriod K y) ∧
    (x=y ∨ ((∃ a : ℕ, 0<a ∧ 0<realKernelPower K a x y) ∧
      ∃ b : ℕ, 0<b ∧ 0<realKernelPower K b y x) → sourceKernelPeriod K x=sourceKernelPeriod K y) := by
  constructor
  · intro hir
    obtain ⟨a,ha,hap⟩ := hir x y
    obtain ⟨b,hb,hbp⟩ := hir y x
    exact ⟨a,b,ha,hb,hap,hbp,(period_comparison_positive_loops K hK hr x y a b ha hb hap hbp).2.2.2.2.2⟩
  · rintro (rfl|⟨hxy,hyx⟩)
    · rfl
    · exact sourceKernelPeriod_eq_of_communicates K hK hr x y hxy hyx

end ProSto.Markov
