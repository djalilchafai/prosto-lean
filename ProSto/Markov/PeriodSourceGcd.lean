import ProSto.Markov.PeriodGcdIndependentOfState
import ProSto.Markov.PeriodReturnEventuallyAllMultiples
import ProSto.Markov.PeriodReturnResidueClasses

/-! The actual PGCD of the source's positive return set. The total definition
uses zero when that set is empty; every theorem for an irreducible kernel at
an actual state derives nonemptiness, positivity and the PGCD property.
Source: ch-markov.tex, periode (i), (iii), (a), (c) and their proof. -/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

def sourcePositiveReturnEnumeration (K : E → E → ℝ) (x : E) : ℕ → ℕ := by
  classical
  exact if h : (PositiveRealReturnTime K x).Nonempty then
    enumerateNonemptyNatSet (PositiveRealReturnTime K x) h else fun _ => 0

/-- One actual period definition, shared by all source conclusions. -/
def sourceKernelPeriod (K : E → E → ℝ) (x : E) : ℕ :=
  returnPeriodGcd (sourcePositiveReturnEnumeration K x)

omit [Countable E] in
theorem sourcePositiveReturnEnumeration_spec (K : E → E → ℝ)
    (hirr : RealKernelIrreducible K) (x : E) :
    (∀ i, sourcePositiveReturnEnumeration K x i ∈ PositiveRealReturnTime K x) ∧
    (∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, sourcePositiveReturnEnumeration K x i = n) ∧
    (∀ i, 0 < sourcePositiveReturnEnumeration K x i) := by
  classical
  have h := positiveRealReturnTime_nonempty_of_irreducible K hirr x
  unfold sourcePositiveReturnEnumeration
  rw [dite_eq_left h]
  exact ⟨enumerateNonemptyNatSet_mem _ h,
    fun _ hn => enumerateNonemptyNatSet_surjective _ h hn,
    fun i => (enumerateNonemptyNatSet_mem _ h i).1⟩

theorem sourceKernelPeriod_pos (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (x : E) :
    0 < sourceKernelPeriod K x :=
  returnPeriodGcd_pos_of_positive_enumeration _ (sourcePositiveReturnEnumeration_spec K hirr x).2.2

theorem sourceKernelPeriod_gcd (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (x : E) :
    ∀ c, (∀ n, n ∈ PositiveRealReturnTime K x → c ∣ n) ↔ c ∣ sourceKernelPeriod K x := by
  obtain ⟨hm, hs, hp⟩ := sourcePositiveReturnEnumeration_spec K hirr x
  exact returnPeriodGcd_characterizes_positiveReturnSet K x _ hp hm hs

theorem sourceKernelPeriod_eq_of_enumeration (K : E → E → ℝ)
    (hirr : RealKernelIrreducible K) (x : E) (times : ℕ → ℕ)
    (hm : ∀ i, times i ∈ PositiveRealReturnTime K x)
    (hs : ∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, times i=n)
    (hp : ∀ i, 0 < times i) : sourceKernelPeriod K x = returnPeriodGcd times := by
  have h₁ := sourceKernelPeriod_gcd K hirr x
  have h₂ := returnPeriodGcd_characterizes_positiveReturnSet K x times hp hm hs
  apply Nat.dvd_antisymm
  · exact (h₂ _).mp ((h₁ _).mpr dvd_rfl)
  · exact (h₁ _).mp ((h₂ _).mpr dvd_rfl)

theorem sourceKernelPeriod_eq (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (x y : E) : sourceKernelPeriod K x=sourceKernelPeriod K y := by
  obtain ⟨hm, hs, hp⟩ := sourcePositiveReturnEnumeration_spec K hirr x
  obtain ⟨hm', hs', hp'⟩ := sourcePositiveReturnEnumeration_spec K hirr y
  exact returnPeriodGcd_eq_of_irreducible K hK hrow hirr x y _ _ hp hm hs hp' hm' hs'

theorem sourcePeriod_compose_positive (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    {m n : ℕ} {x y z : E} (hm : 0 < realKernelPower K m x y)
    (hn : 0 < realKernelPower K n y z) : 0 < realKernelPower K (m+n) x z := by
  have hb := (realKernelPower_bounds_and_convolution_summable K hK hrow).2
  apply (realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mpr
  have hp := ENNReal.mul_pos
    (ne_of_gt ((realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mp hm))
    (ne_of_gt ((realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mp hn))
  rw [countableKernelPower_add]
  exact lt_of_lt_of_le hp (ENNReal.le_tsum (f := fun w => countableKernelPower (realKernelENN K) m x w *
    countableKernelPower (realKernelENN K) n w z) y)

/-- This is the source's finite-prefix PGCD/Bézout/Euclidean argument, now
with no auxiliary enumeration or semigroup premise. -/
theorem sourceKernelPeriod_eventual_returns (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (x : E) :
    ∃ N, ∀ n, N ≤ n → 0 < realKernelPower K (n * sourceKernelPeriod K x) x x := by
  obtain ⟨times, a, hm, hs, hp, ha, _, _, _, hl⟩ :=
    exists_eventually_all_positive_return_multiples K hK hrow hirr x
  have he := sourceKernelPeriod_eq_of_enumeration K hirr x times hm hs hp
  refine ⟨a*(a+sourceKernelPeriod K x), fun n hn => ?_⟩
  apply (hl (n*sourceKernelPeriod K x) ?_ ?_).2
  · rw [← he]
    exact hn.trans (Nat.le_mul_of_pos_right n (sourceKernelPeriod_pos K hirr x))
  · rw [← he]
    exact dvd_mul_left _ _

/-- A self-loop forces the actual common period to be one. -/
theorem sourceKernelPeriod_one_of_self_loop (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) {x : E} (hx : 0 < K x x) (z : E) :
    sourceKernelPeriod K z=1 := by
  have hret : 1 ∈ PositiveRealReturnTime K x := by
    refine ⟨by omega, ?_⟩
    simpa [realKernelPower, realKernelComp] using hx
  have hd := (sourceKernelPeriod_gcd K hirr x _).mpr dvd_rfl 1 hret
  rw [sourceKernelPeriod_eq K hK hrow hirr z x]
  exact Nat.dvd_one.mp hd

/-- The graph skeleton determines positivity of every iterate, including n=0. -/
theorem sourcePeriod_power_support_iff (K L : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hKrow : ∀ x, ∑' y, K x y=1)
    (hL : ∀ x y, 0 ≤ L x y) (hLrow : ∀ x, ∑' y, L x y=1)
    (hs : ∀ x y, 0 < K x y ↔ 0 < L x y) (n : ℕ) (x y : E) :
    0 < realKernelPower K n x y ↔ 0 < realKernelPower L n x y := by
  have transfer (A B : E → E → ℝ) (h : ∀ x y, 0 < A x y → 0 < B x y)
      {n : ℕ} {x y : E} (hp : PositiveTransitionSequence A x y n) :
      PositiveTransitionSequence B x y n := by
    induction hp with
    | nil => exact .nil _
    | snoc hp hz ih => exact .snoc ih (h _ _ hz)
  have hbK := (realKernelPower_bounds_and_convolution_summable K hK hKrow).2
  have hbL := (realKernelPower_bounds_and_convolution_summable L hL hLrow).2
  rw [realKernelPower_pos_iff_countableKernelPower_pos K hK hbK,
    realKernelPower_pos_iff_countableKernelPower_pos L hL hbL]
  exact ⟨fun h => iterate_pos_of_positive_transition_sequence L
      (transfer K L (fun x y => (hs x y).mp) (positive_transition_sequence_of_iterate_pos K n x y h)),
    fun h => iterate_pos_of_positive_transition_sequence K
      (transfer L K (fun x y => (hs x y).mpr) (positive_transition_sequence_of_iterate_pos L n x y h))⟩

theorem sourceKernelPeriod_eq_of_skeleton (K L : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hKrow : ∀ x, ∑' y, K x y=1)
    (hL : ∀ x y, 0 ≤ L x y) (hLrow : ∀ x, ∑' y, L x y=1)
    (hs : ∀ x y, 0 < K x y ↔ 0 < L x y) (x : E) :
    sourceKernelPeriod K x = sourceKernelPeriod L x := by
  have he : PositiveRealReturnTime K x=PositiveRealReturnTime L x := by
    ext n
    exact and_congr_right (fun _ => sourcePeriod_power_support_iff K L hK hKrow hL hLrow hs n x x)
  classical
  exact congrArg (fun S : Set ℕ => returnPeriodGcd
    (if h : S.Nonempty then enumerateNonemptyNatSet S h else fun _ => 0)) he

end ProSto.Markov
