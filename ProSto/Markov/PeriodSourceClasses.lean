import ProSto.Markov.PeriodSourceGcd
import ProSto.Markov.PeriodSkeletonCommunicationClasses

/-! The actual cyclic partition of the source period theorem. All enumeration,
return-semigroup and residue assumptions of earlier arithmetic stages are
constructed from the original stochastic irreducible kernel here.
Source: ch-markov.tex, periode (ii), (iii), (b). -/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

abbrev sourcePeriodIndex (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (z x : E) :
    Fin (sourceKernelPeriod K z) :=
  positiveTransitionResidueIndex K hirr z x (sourcePositiveReturnEnumeration K z)
    (sourcePositiveReturnEnumeration_spec K hirr z).2.2

def sourcePeriodClass (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (z : E)
    (i : Fin (sourceKernelPeriod K z)) : Set E := {x | sourcePeriodIndex K hirr z x=i}

def sourcePeriodNext (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (z : E)
    (i : Fin (sourceKernelPeriod K z)) : Fin (sourceKernelPeriod K z) :=
  ⟨(i.val+1)%sourceKernelPeriod K z, Nat.mod_lt _ (sourceKernelPeriod_pos K hirr z)⟩

theorem sourcePeriodClasses_partition (K : E → E → ℝ) (hirr : RealKernelIrreducible K) (z : E) :
    (∀ x, ∃! i, x ∈ sourcePeriodClass K hirr z i) ∧
    (⋃ i, sourcePeriodClass K hirr z i)=Set.univ ∧
    (∀ i j, i≠j → Disjoint (sourcePeriodClass K hirr z i) (sourcePeriodClass K hirr z j)) := by
  exact ⟨positiveTransitionResidueClasses_partition K hirr z _ _,
    positiveTransitionResidueClasses_cover K hirr z _ _,
    fun _ _ hij => positiveTransitionResidueClasses_disjoint K hirr z _ _ hij⟩

theorem sourcePeriodClass_nonempty (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z)) :
    (sourcePeriodClass K hirr z i).Nonempty := by
  obtain ⟨hm, hs, hp⟩ := sourcePositiveReturnEnumeration_spec K hirr z
  exact positiveTransitionResidueClass_nonempty K hK hrow hirr z _ hp hm hs i

/-- Literal powers of the actual ENNReal skeleton kernel, including exponent zero. -/
theorem sourcePeriod_countable_power_mul (K : E → E → ℝ≥0∞) (d q : ℕ) :
    countableKernelPower (countableKernelPower K d) q = countableKernelPower K (d*q) := by
  induction q with
  | zero => simp [countableKernelPower]
  | succ q ih =>
    ext x y
    change countableKernelComp (countableKernelPower (countableKernelPower K d) q)
      (countableKernelPower K d) x y = _
    rw [ih]
    change (∑' w, countableKernelPower K (d*q) x w * countableKernelPower K d w y) = _
    rw [← countableKernelPower_add]
    congr 2

/-- The actual source P^d, with its original real iterate embedded entrywise. -/
def sourcePeriodSkeleton (K : E → E → ℝ) (z : E) : E → E → ℝ≥0∞ :=
  realKernelENN (realKernelPower K (sourceKernelPeriod K z))

theorem sourcePeriodSkeleton_eq (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1) (z : E) :
    sourcePeriodSkeleton K z = countableKernelPower (realKernelENN K) (sourceKernelPeriod K z) := by
  ext x y
  exact ofReal_realKernelPower_eq_countableKernelPower K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ x y

/-- A positive-time skeleton connection exists exactly within one residue
fiber; consequently these nonempty fibers are exactly its communication classes. -/
theorem sourcePeriodSkeleton_communicates_iff (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z x y : E) :
    (∃ q : ℕ, 0 < q ∧ 0 < countableKernelPower (sourcePeriodSkeleton K z) q x y) ↔
      sourcePeriodIndex K hirr z x = sourcePeriodIndex K hirr z y := by
  obtain ⟨hm, hs, hp⟩ := sourcePositiveReturnEnumeration_spec K hirr z
  have hb := (realKernelPower_bounds_and_convolution_summable K hK hrow).2
  rw [sourcePeriodSkeleton_eq K hK hrow z]
  constructor
  · rintro ⟨q, hq, hxy⟩
    by_contra hne
    apply no_skeleton_transition_between_distinct_residueClasses K hK hrow hirr z x y
      _ hp hm hs hne rfl rfl
    refine ⟨q, hq, ?_⟩
    apply (realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mpr
    simpa only [sourcePeriod_countable_power_mul, sourceKernelPeriod] using hxy
  · intro he
    have hc := positiveTransitionResidueClass_mutually_communicates_under_power K hK hrow hirr z x y
      _ hp hm hs (i := sourcePeriodIndex K hirr z x) rfl he.symm
    obtain ⟨q, hq, hxy⟩ := hc.1
    refine ⟨q, hq, ?_⟩
    rw [sourcePeriod_countable_power_mul]
    exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mp hxy

theorem sourcePeriodIndex_step (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z x y : E) (hxy : 0 < K x y) :
    sourcePeriodIndex K hirr z y = sourcePeriodNext K hirr z (sourcePeriodIndex K hirr z x) := by
  obtain ⟨hm, hs, hp⟩ := sourcePositiveReturnEnumeration_spec K hirr z
  exact positiveTransitionResidueIndex_step K hK hrow hirr z x y _ hp hm hs hxy

/-- The source's literal cyclic transition probability P(x,C_(i+1))=1,
written as the sum of the kernel against the class indicator. -/
theorem sourcePeriodClass_cyclic_mass (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    {x : E} (hx : x ∈ sourcePeriodClass K hirr z i) :
    (∑' y, (sourcePeriodClass K hirr z (sourcePeriodNext K hirr z i)).indicator (K x) y)=1 := by
  classical
  rw [← hrow x]
  apply tsum_congr
  intro y
  by_cases h : y ∈ sourcePeriodClass K hirr z (sourcePeriodNext K hirr z i)
  · exact Set.indicator_of_mem h _
  · have hzero : K x y=0 := by
      apply le_antisymm _ (hK x y)
      by_contra hn
      have he := sourcePeriodIndex_step K hK hrow hirr z x y (lt_of_not_ge hn)
      change sourcePeriodIndex K hirr z x=i at hx
      rw [hx] at he
      exact h he
    simp [Set.indicator_of_notMem h, hzero]

/-- Every positive n-step entry advances n classes. The proof includes n=0,
where positivity of the identity kernel forces the states to coincide. -/
theorem sourcePeriodIndex_power (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) {n : ℕ} {x y : E}
    (hxy : 0 < realKernelPower K n x y) :
    (sourcePeriodIndex K hirr z y).val =
      ((sourcePeriodIndex K hirr z x).val+n)%sourceKernelPeriod K z := by
  have hb := (realKernelPower_bounds_and_convolution_summable K hK hrow).2
  have hpath := positive_transition_sequence_of_iterate_pos K n x y
    ((realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mp hxy)
  clear hxy
  induction hpath with
  | nil => simp [Nat.mod_eq_of_lt (sourcePeriodIndex K hirr z _).isLt]
  | @snoc w y n path hwy ih =>
    have hs := congrArg Fin.val (sourcePeriodIndex_step K hK hrow hirr z w y hwy)
    change (sourcePeriodIndex K hirr z y).val =
      ((sourcePeriodIndex K hirr z w).val+1)%sourceKernelPeriod K z at hs
    rw [hs, ih]
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- Eventual positivity throughout one class, for this same actual period. -/
theorem sourcePeriodClass_eventual (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z x y : E)
    (he : sourcePeriodIndex K hirr z x = sourcePeriodIndex K hirr z y) :
    ∃ r, ∀ n, r ≤ n → 0 < realKernelPower K (n*sourceKernelPeriod K z) x y := by
  obtain ⟨N, hN⟩ := sourceKernelPeriod_eventual_returns K hK hrow hirr y
  obtain ⟨q, hq, hxy⟩ := (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y).mpr he
  rw [sourcePeriodSkeleton_eq K hK hrow z, sourcePeriod_countable_power_mul] at hxy
  have hreal := (realKernelPower_pos_iff_countableKernelPower_pos K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mpr hxy
  refine ⟨N+q, fun n hn => ?_⟩
  have hlo := hN (n-q) (by omega)
  rw [← sourceKernelPeriod_eq K hK hrow hirr z y] at hlo
  have hc := sourcePeriod_compose_positive K hK hrow hreal hlo
  convert hc using 1
  rw [Nat.mul_comm (sourceKernelPeriod K z) q, ← Nat.add_mul, Nat.add_sub_of_le (by omega : q ≤ n)]

/-- The source finite-state bound follows from nonempty disjoint fibers. -/
theorem sourceKernelPeriod_le_card [Fintype E] (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) : sourceKernelPeriod K z ≤ Fintype.card E := by
  have hs : Function.Surjective (sourcePeriodIndex K hirr z) := by
    intro i
    obtain ⟨x, hx⟩ := sourcePeriodClass_nonempty K hK hrow hirr z i
    exact ⟨x, hx⟩
  simpa using Fintype.card_le_of_surjective _ hs

/-- Aperiodicity gives eventual positivity between every ordered pair. -/
theorem sourceKernelPeriod_one_eventual (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (hd : sourceKernelPeriod K z=1) (x y : E) :
    ∃ r, ∀ n, r ≤ n → 0 < realKernelPower K n x y := by
  have he : sourcePeriodIndex K hirr z x=sourcePeriodIndex K hirr z y := by
    apply Fin.ext
    have hx := (sourcePeriodIndex K hirr z x).isLt
    have hy := (sourcePeriodIndex K hirr z y).isLt
    have hx' : (sourcePeriodIndex K hirr z x).val < 1 := lt_of_lt_of_eq hx hd
    have hy' : (sourcePeriodIndex K hirr z y).val < 1 := lt_of_lt_of_eq hy hd
    omega
  obtain ⟨r, hr⟩ := sourcePeriodClass_eventual K hK hrow hirr z x y he
  exact ⟨r, fun n hn => by simpa [hd] using hr n hn⟩

end ProSto.Markov
