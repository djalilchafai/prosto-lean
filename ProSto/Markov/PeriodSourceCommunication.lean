import ProSto.Markov.PeriodSourceGcd

/-! The proof of source periode (i) explicitly notes that period is a class
property even without global irreducibility. This local theorem derives that
extension from actual positive paths both ways, for the same actual PGCD. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

omit [Countable E] in
theorem sourceKernelPeriod_gcd_of_nonempty (K : E → E → ℝ) (x : E)
    (h : (PositiveRealReturnTime K x).Nonempty) :
    ∀ c, (∀ n, n ∈ PositiveRealReturnTime K x → c ∣ n) ↔ c ∣ sourceKernelPeriod K x := by
  classical
  unfold sourceKernelPeriod sourcePositiveReturnEnumeration
  rw [dite_eq_left h]
  exact returnPeriodGcd_characterizes_returnSet _ _
    (fun i => (enumerateNonemptyNatSet_mem _ h i).1)
    (enumerateNonemptyNatSet_mem _ h)
    (fun _ hn => enumerateNonemptyNatSet_surjective _ h hn)

private theorem period_dvd_of_positive_connections (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    {x y : E} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hxy : 0 < realKernelPower K a x y) (hyx : 0 < realKernelPower K b y x) :
    sourceKernelPeriod K x ∣ sourceKernelPeriod K y := by
  have hretx : a+b ∈ PositiveRealReturnTime K x :=
    ⟨by omega, sourcePeriod_compose_positive K hK hrow hxy hyx⟩
  have hrety : b+a ∈ PositiveRealReturnTime K y :=
    ⟨by omega, sourcePeriod_compose_positive K hK hrow hyx hxy⟩
  have hcharx := sourceKernelPeriod_gcd_of_nonempty K x ⟨_, hretx⟩
  have hchary := sourceKernelPeriod_gcd_of_nonempty K y ⟨_, hrety⟩
  apply (hchary _).mp
  intro n hn
  have hret : (a+n)+b ∈ PositiveRealReturnTime K x :=
    ⟨by omega, sourcePeriod_compose_positive K hK hrow
      (sourcePeriod_compose_positive K hK hrow hxy hn.2) hyx⟩
  have hd₁ := (hcharx _).mpr dvd_rfl (a+b) hretx
  have hd₂ := (hcharx _).mpr dvd_rfl ((a+n)+b) hret
  have he : (a+n)+b=(a+b)+n := by omega
  rw [he] at hd₂
  have hd := Nat.dvd_sub hd₂ hd₁
  simpa using hd

/-- Period is constant on each positive-time communication class; global
irreducibility is not a hypothesis of this extension. -/
theorem sourceKernelPeriod_eq_of_communicates (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (x y : E)
    (hxy : ∃ a : ℕ, 0 < a ∧ 0 < realKernelPower K a x y)
    (hyx : ∃ b : ℕ, 0 < b ∧ 0 < realKernelPower K b y x) :
    sourceKernelPeriod K x=sourceKernelPeriod K y := by
  obtain ⟨a, ha, hxy⟩ := hxy
  obtain ⟨b, hb, hyx⟩ := hyx
  exact Nat.dvd_antisymm
    (period_dvd_of_positive_connections K hK hrow ha hb hxy hyx)
    (period_dvd_of_positive_connections K hK hrow hb ha hyx hxy)

omit [Countable E] in
/-- Totalization outside the source hypotheses: no positive returns gives
period zero. Positivity is derived only in the nonempty-return situation. -/
theorem sourceKernelPeriod_zero_of_no_returns (K : E → E → ℝ) (x : E)
    (h : ¬ (PositiveRealReturnTime K x).Nonempty) : sourceKernelPeriod K x=0 := by
  classical
  simp [sourceKernelPeriod, sourcePositiveReturnEnumeration, h, returnPeriodGcd, returnPrefixGcd]
  exact ⟨0, by simp⟩

end ProSto.Markov
