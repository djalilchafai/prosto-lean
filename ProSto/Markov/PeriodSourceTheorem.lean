import ProSto.Markov.PeriodSourceClasses
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.SourceKernelFinitePathSums

/-! Full original source `periode` (ch-markov.tex 2394–2423 and proof
2445–2555). A base state z is explicit, as in the source construction; thus
no inhabitance is silently manufactured for an empty state space. The only
kernel hypotheses are nonnegative stochastic rows and source irreducibility.
All conclusions share `sourceKernelPeriod K z`, the actual PGCD of positive
return times, and its actual least-transition-time residue partition. -/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

omit [Countable E] [DecidableEq E] in
theorem sourcePeriodENN_rows (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1) :
    ∀ x, ∑' y, realKernelENN K x y=1 := by
  intro x
  have hsum : Summable (K x) := by
    by_contra h
    have hz := tsum_eq_zero_of_not_summable h
    rw [hrow x] at hz
    norm_num at hz
  change (∑' y, ENNReal.ofReal (K x y))=1
  rw [← ENNReal.ofReal_tsum_of_nonneg (hK x) hsum, hrow x]
  simp

theorem sourcePeriodSkeleton_stochastic (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1) (z : E) :
    ∀ x, ∑' y, sourcePeriodSkeleton K z x y=1 := by
  rw [sourcePeriodSkeleton_eq K hK hrow z]
  exact sourceKernelPower_row_sum _ (sourcePeriodENN_rows K hK hrow) _

/-- The relation is literal two-way positive-time communication for the
actual skeleton kernel, rather than a residue equality substituted for it. -/
def sourcePeriodCommunicationSetoid (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) : Setoid E where
  r x y := (∃ q : ℕ, 0 < q ∧ 0 < countableKernelPower (sourcePeriodSkeleton K z) q x y) ∧
    (∃ q : ℕ, 0 < q ∧ 0 < countableKernelPower (sourcePeriodSkeleton K z) q y x)
  iseqv := by
    refine ⟨?_, fun h => h.symm, ?_⟩
    · intro x
      exact ⟨(sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x x).mpr rfl,
        (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x x).mpr rfl⟩
    · intro x y w hxy hyw
      have h₁ := (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y).mp hxy.1
      have h₂ := (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z y w).mp hyw.1
      exact ⟨(sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x w).mpr (h₁.trans h₂),
        (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z w x).mpr (h₁.trans h₂).symm⟩

/-- Exactly d actual communication classes, as an explicit bijection with
Fin d. Nonemptiness of every residue fiber proves surjectivity. -/
def sourcePeriodCommunicationEquiv (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    Quotient (sourcePeriodCommunicationSetoid K hK hrow hirr z) ≃ Fin (sourceKernelPeriod K z) := by
  let f : Quotient (sourcePeriodCommunicationSetoid K hK hrow hirr z) → Fin (sourceKernelPeriod K z) :=
    Quotient.lift (sourcePeriodIndex K hirr z) (fun x y h =>
      (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y).mp h.1)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_)
    change sourcePeriodIndex K hirr z x = sourcePeriodIndex K hirr z y at hxy
    apply Quotient.sound
    exact ⟨(sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y).mpr hxy,
      (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z y x).mpr hxy.symm⟩
  · intro i
    obtain ⟨x, hx⟩ := sourcePeriodClass_nonempty K hK hrow hirr z i
    exact ⟨Quotient.mk _ x, hx⟩

theorem sourcePeriod_finite_bound (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    Finite E → sourceKernelPeriod K z ≤ Nat.card E := by
  intro hfinite
  let := hfinite
  let := Fintype.ofFinite E
  simpa only [Nat.card_eq_fintype_card] using sourceKernelPeriod_le_card K hK hrow hirr z

/-- Every numbered source clause and its three stated consequences, with one
actual period, actual P^d communication classes and the original hypotheses. -/
theorem sourceKernel_periode (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    0 < sourceKernelPeriod K z ∧
    (∀ x, sourceKernelPeriod K x=sourceKernelPeriod K z) ∧
    (∀ x c, (∀ n, n ∈ PositiveRealReturnTime K x → c ∣ n) ↔ c ∣ sourceKernelPeriod K z) ∧
    (∀ i, (sourcePeriodClass K hirr z i).Nonempty) ∧
    (∀ x, ∃! i, x ∈ sourcePeriodClass K hirr z i) ∧
    (⋃ i, sourcePeriodClass K hirr z i)=Set.univ ∧
    (∀ i j, i≠j → Disjoint (sourcePeriodClass K hirr z i) (sourcePeriodClass K hirr z j)) ∧
    Nonempty (Quotient (sourcePeriodCommunicationSetoid K hK hrow hirr z) ≃ Fin (sourceKernelPeriod K z)) ∧
    (∀ x, ∑' y, sourcePeriodSkeleton K z x y=1) ∧
    (∀ i x, x ∈ sourcePeriodClass K hirr z i →
      (∑' y, (sourcePeriodClass K hirr z (sourcePeriodNext K hirr z i)).indicator (K x) y)=1) ∧
    (∀ n x y, 0 < realKernelPower K n x y →
      (sourcePeriodIndex K hirr z y).val=((sourcePeriodIndex K hirr z x).val+n)%sourceKernelPeriod K z) ∧
    (∀ i x y, x ∈ sourcePeriodClass K hirr z i → y ∈ sourcePeriodClass K hirr z i →
      ∃ r, ∀ n, r ≤ n → 0 < realKernelPower K (n*sourceKernelPeriod K z) x y) ∧
    (Finite E → sourceKernelPeriod K z ≤ Nat.card E) ∧
    ((∃ x, 0 < K x x) → sourceKernelPeriod K z=1) ∧
    (sourceKernelPeriod K z=1 → ∀ x y, ∃ r, ∀ n, r ≤ n → 0 < realKernelPower K n x y) ∧
    (∀ L : E → E → ℝ, (∀ x y, 0 ≤ L x y) → (∀ x, ∑' y, L x y=1) →
      (∀ x y, 0 < K x y ↔ 0 < L x y) → sourceKernelPeriod L z=sourceKernelPeriod K z) := by
  obtain ⟨hpart, hcover, hdisj⟩ := sourcePeriodClasses_partition K hirr z
  refine ⟨sourceKernelPeriod_pos K hirr z,
    fun x => sourceKernelPeriod_eq K hK hrow hirr x z, ?_,
    sourcePeriodClass_nonempty K hK hrow hirr z, hpart, hcover, hdisj,
    ⟨sourcePeriodCommunicationEquiv K hK hrow hirr z⟩,
    sourcePeriodSkeleton_stochastic K hK hrow z, ?_, ?_, ?_,
    sourcePeriod_finite_bound K hK hrow hirr z, ?_,
    fun hd => sourceKernelPeriod_one_eventual K hK hrow hirr z hd, ?_⟩
  · intro x c
    rw [← sourceKernelPeriod_eq K hK hrow hirr x z]
    exact sourceKernelPeriod_gcd K hirr x c
  · intro i x hx
    exact sourcePeriodClass_cyclic_mass K hK hrow hirr z i hx
  · intro n x y hxy
    exact sourcePeriodIndex_power K hK hrow hirr z hxy
  · intro i x y hx hy
    exact sourcePeriodClass_eventual K hK hrow hirr z x y (hx.trans hy.symm)
  · rintro ⟨x, hx⟩
    exact sourceKernelPeriod_one_of_self_loop K hK hrow hirr hx z
  · intro L hL hLrow hs
    exact (sourceKernelPeriod_eq_of_skeleton K L hK hrow hL hLrow hs z).symm

end ProSto.Markov
