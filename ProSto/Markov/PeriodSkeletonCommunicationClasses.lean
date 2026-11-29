import ProSto.Markov.PeriodReturnResidueClasses

/-!
# Communication classes of the period skeleton

Source: `ch-markov.tex`, proof of `periode` (ii), lines 2480–2500. The
same-residue argument composes a path `z → x`, a path `x → y`, and compares
their lengths modulo the return PGCD. The separation argument composes
`x → y` with a `P^d` transition `y → z`, then compares the residue of the
resulting `x → z` path. Thus the residue fibers are precisely the
communication classes of the `d`-skeleton, in the positive-time convention
used by the course.
-/

namespace ProSto.Markov

open scoped ENNReal

variable {α : Type*} [Countable α] [DecidableEq α]

/-- A positive summand in Chapman–Kolmogorov is a lower bound for the
composed kernel power. -/
private theorem countableKernelPower_add_lower_bound_skeleton
    (K : α → α → ℝ≥0∞) (m n : ℕ) (x y z : α) :
    countableKernelPower K m x y * countableKernelPower K n y z ≤
      countableKernelPower K (m + n) x z := by
  rw [countableKernelPower_add]
  exact ENNReal.le_tsum (f := fun w =>
    countableKernelPower K m x w * countableKernelPower K n w z) y

/-- A positive countable ENNReal sum has a positive summand. -/
private theorem exists_pos_of_ennreal_tsum_pos_skeleton {f : α → ℝ≥0∞}
    (h : 0 < ∑' y, f y) : ∃ y, 0 < f y := by
  by_contra hnone
  have hall : ∀ y, f y = 0 := by
    intro y
    by_contra hne
    exact hnone ⟨y, pos_iff_ne_zero.mpr hne⟩
  have hzero : (∑' y, f y) = 0 := ENNReal.tsum_eq_zero.mpr hall
  rw [hzero] at h
  exact (lt_irrefl 0 h)

/-- Composition of two positive real-kernel powers, using the course's
Chapman–Kolmogorov formula and the explicit real/ENNReal bridge. -/
private theorem realKernelPower_compose_positive_skeleton
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    {m n : ℕ} {x y z : α}
    (hm : 0 < realKernelPower K m x y)
    (hn : 0 < realKernelPower K n y z) :
    0 < realKernelPower K (m + n) x z := by
  have hbounds := realKernelPower_bounds_and_convolution_summable K hK hKrow
  have hmENN := (realKernelPower_pos_iff_countableKernelPower_pos K hK
    hbounds.2 m x y).mp hm
  have hnENN := (realKernelPower_pos_iff_countableKernelPower_pos K hK
    hbounds.2 n y z).mp hn
  have hproduct : 0 <
      countableKernelPower (realKernelENN K) m x y *
        countableKernelPower (realKernelENN K) n y z :=
    ENNReal.mul_pos (ne_of_gt hmENN) (ne_of_gt hnENN)
  have hcomposition := countableKernelPower_add_lower_bound_skeleton
    (realKernelENN K) m n x y z
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
    (m + n) x z).mpr (lt_of_lt_of_le hproduct hcomposition)

/-- Return-GCD divisibility for every positive return time in the source set. -/
private theorem returnPeriod_dvd_every_positive_return
    (K : α → α → ℝ) (x : α) (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    {n : ℕ} (hn : n ∈ PositiveRealReturnTime K x) :
    returnPeriodGcd returnTimes ∣ n := by
  have hchar := returnPeriodGcd_characterizes_positiveReturnSet K x returnTimes
    hReturnPositive hReturnMember hReturnSurjective
  exact (hchar (returnPeriodGcd returnTimes)).2 (Nat.dvd_refl _ ) n hn

/-- Any two states in one residue fiber communicate by a positive power of
the period skeleton `P^d`. The first direction follows the source proof:
choose positive `x → y` and `x → z` lengths with the common residue, compose
`z → x` with `x → y`, and use divisibility by the return PGCD to write the
resulting length as a positive multiple of `d`. -/
private theorem residueClass_transition_direction
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y z : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    {i : Fin (returnPeriodGcd returnTimes)}
    (hy : y ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i)
    (hz : z ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i) :
    ∃ q : ℕ, 0 < q ∧
      0 < realKernelPower K (returnPeriodGcd returnTimes * q) z y := by
  let d := returnPeriodGcd returnTimes
  have hd : 0 < d := returnPeriodGcd_pos_of_positive_enumeration
    returnTimes hReturnPositive
  obtain ⟨n, hnpos, hnxy⟩ := hirr x y
  obtain ⟨m, hmpos, hmxz⟩ := hirr x z
  obtain ⟨ell, hellpos, hellzx⟩ := hirr z x
  have hnTransition : n ∈ PositiveRealTransitionTime K x y := ⟨hnpos, hnxy⟩
  have hmTransition : m ∈ PositiveRealTransitionTime K x z := ⟨hmpos, hmxz⟩
  have hnResidue := positiveTransitionTime_remainder_eq_residueIndex
    K hK hKrow hirr x y returnTimes hReturnPositive hReturnMember
    hReturnSurjective hnTransition
  have hmResidue := positiveTransitionTime_remainder_eq_residueIndex
    K hK hKrow hirr x z returnTimes hReturnPositive hReturnMember
    hReturnSurjective hmTransition
  have hyIndex :
      positiveTransitionResidueIndex K hirr x y returnTimes hReturnPositive = i := by
    simpa [positiveTransitionResidueClass] using hy
  have hzIndex :
      positiveTransitionResidueIndex K hirr x z returnTimes hReturnPositive = i := by
    simpa [positiveTransitionResidueClass] using hz
  have hnMod : n % d = i.val := by
    simpa [d, hyIndex] using hnResidue
  have hmMod : m % d = i.val := by
    simpa [d, hzIndex] using hmResidue
  have hReturn : m + ell ∈ PositiveRealReturnTime K x := by
    refine ⟨by omega, ?_⟩
    exact realKernelPower_compose_positive_skeleton K hK hKrow hmxz hellzx
  have hDvd := returnPeriod_dvd_every_positive_return K x returnTimes
    hReturnPositive hReturnMember hReturnSurjective hReturn
  have hReturnMod : (m + ell) % d = 0 := Nat.mod_eq_zero_of_dvd (by simpa [d] using hDvd)
  have hPathMod : (ell + n) % d = 0 := by
    calc
      (ell + n) % d = (ell % d + n % d) % d := Nat.add_mod _ _ _
      _ = (ell % d + m % d) % d := by rw [hnMod, hmMod]
      _ = (ell + m) % d := (Nat.add_mod _ _ _).symm
      _ = (m + ell) % d := by rw [Nat.add_comm ell m]
      _ = 0 := hReturnMod
  have hPathDvd : d ∣ ell + n := Nat.dvd_iff_mod_eq_zero.mpr hPathMod
  obtain ⟨q, hq⟩ := hPathDvd
  have hqpos : 0 < q := by
    by_contra h
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos h
    rw [hqzero] at hq
    simp at hq
    omega
  have hzn : 0 < realKernelPower K (ell + n) z y :=
    realKernelPower_compose_positive_skeleton K hK hKrow hellzx hnxy
  refine ⟨q, hqpos, ?_⟩
  change 0 < realKernelPower K (d * q) z y
  rw [← hq]
  exact hzn

/-- Any two states in the same residue class communicate in both directions
under the `d`-skeleton. -/
theorem positiveTransitionResidueClass_mutually_communicates_under_power
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y z : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    {i : Fin (returnPeriodGcd returnTimes)}
    (hy : y ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i)
    (hz : z ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i) :
    (∃ q : ℕ, 0 < q ∧
      0 < realKernelPower K (returnPeriodGcd returnTimes * q) y z) ∧
    (∃ q : ℕ, 0 < q ∧
      0 < realKernelPower K (returnPeriodGcd returnTimes * q) z y) := by
  constructor
  · exact residueClass_transition_direction K hK hKrow hirr x z y returnTimes
      hReturnPositive hReturnMember hReturnSurjective hz hy
  · exact residueClass_transition_direction K hK hKrow hirr x y z returnTimes
      hReturnPositive hReturnMember hReturnSurjective hy hz

/-- No positive-time transition of the `d`-skeleton can connect two distinct
residue fibers. This is the source's contradiction modulo `d`. -/
theorem no_skeleton_transition_between_distinct_residueClasses
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y z : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    {i j : Fin (returnPeriodGcd returnTimes)} (hij : i ≠ j)
    (hy : y ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i)
    (hz : z ∈ positiveTransitionResidueClass K hirr x returnTimes hReturnPositive j) :
    ¬ ∃ q : ℕ, 0 < q ∧
      0 < realKernelPower K (returnPeriodGcd returnTimes * q) y z := by
  rintro ⟨q, hqpos, hSkeleton⟩
  let d := returnPeriodGcd returnTimes
  have hd : 0 < d := returnPeriodGcd_pos_of_positive_enumeration
    returnTimes hReturnPositive
  obtain ⟨m, hmpos, hmxy⟩ := hirr x y
  have hmTransition : m ∈ PositiveRealTransitionTime K x y := ⟨hmpos, hmxy⟩
  have hmResidue := positiveTransitionTime_remainder_eq_residueIndex
    K hK hKrow hirr x y returnTimes hReturnPositive hReturnMember
    hReturnSurjective hmTransition
  have hyIndex :
      positiveTransitionResidueIndex K hirr x y returnTimes hReturnPositive = i := by
    simpa [positiveTransitionResidueClass] using hy
  have hzIndex :
      positiveTransitionResidueIndex K hirr x z returnTimes hReturnPositive = j := by
    simpa [positiveTransitionResidueClass] using hz
  have hmMod : m % d = i.val := by
    simpa [d, hyIndex] using hmResidue
  have hCombined : m + d * q ∈ PositiveRealTransitionTime K x z := by
    refine ⟨by omega, ?_⟩
    exact realKernelPower_compose_positive_skeleton K hK hKrow hmxy hSkeleton
  have hCombinedResidue := positiveTransitionTime_remainder_eq_residueIndex
    K hK hKrow hirr x z returnTimes hReturnPositive hReturnMember
    hReturnSurjective hCombined
  have hCombinedClass : (m + d * q) % d = j.val := by
    simpa [d, hzIndex] using hCombinedResidue
  have hDvdMultiple : d ∣ d * q := ⟨q, rfl⟩
  have hMultipleMod : (d * q) % d = 0 := Nat.mod_eq_zero_of_dvd hDvdMultiple
  have hKeepResidue : (m + d * q) % d = m % d := by
    rw [Nat.add_mod, hMultipleMod]
    simp
  have hval : i.val = j.val := by
    calc
      i.val = m % d := hmMod.symm
      _ = (m + d * q) % d := hKeepResidue.symm
      _ = j.val := hCombinedClass
  exact hij (Fin.ext hval)

/-- Every residue fiber is nonempty. For `i=0`, the state `x` belongs to
`C₀`. For `0<i<d`, choose a positive return time `m` divisible by `d`,
split its Chapman–Kolmogorov sum at time `i`, and extract an intermediate
state with positive `x→y` and `y→x` powers. The residue theorem then puts
that state in `Cᵢ`. -/
theorem positiveTransitionResidueClass_nonempty
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    (i : Fin (returnPeriodGcd returnTimes)) :
    (positiveTransitionResidueClass K hirr x returnTimes hReturnPositive i).Nonempty := by
  let d := returnPeriodGcd returnTimes
  have hd : 0 < d := returnPeriodGcd_pos_of_positive_enumeration
    returnTimes hReturnPositive
  let m := returnTimes 0
  have hmPos : 0 < m := hReturnPositive 0
  have hmReturn : m ∈ PositiveRealReturnTime K x := hReturnMember 0
  have hReturnGcd := returnPeriod_dvd_every_positive_return K x returnTimes
    hReturnPositive hReturnMember hReturnSurjective hmReturn
  have hmMod : m % d = 0 := Nat.mod_eq_zero_of_dvd (by simpa [d] using hReturnGcd)
  have hbounds := realKernelPower_bounds_and_convolution_summable K hK hKrow
  have hmENN : 0 < countableKernelPower (realKernelENN K) m x x :=
    (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2 m x x).mp
      hmReturn.2
  by_cases hi0 : i.val = 0
  · refine ⟨x, ?_⟩
    have htime : m ∈ PositiveRealTransitionTime K x x := hmReturn
    have hres := positiveTransitionTime_remainder_eq_residueIndex
      K hK hKrow hirr x x returnTimes hReturnPositive hReturnMember
      hReturnSurjective htime
    have hindexVal :
        (positiveTransitionResidueIndex K hirr x x returnTimes hReturnPositive).val = 0 := by
      calc
        (positiveTransitionResidueIndex K hirr x x returnTimes hReturnPositive).val = m % d := by
          simpa [d] using hres.symm
        _ = 0 := hmMod
    have hindex :
        positiveTransitionResidueIndex K hirr x x returnTimes hReturnPositive = i := by
      apply Fin.ext
      rw [hindexVal, hi0]
    simpa [positiveTransitionResidueClass] using hindex
  · have hiPos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hiLt : i.val < d := i.isLt
    have hdLeM : d ≤ m := Nat.le_of_dvd hmPos (by simpa [d] using hReturnGcd)
    have hiLtM : i.val < m := lt_of_lt_of_le hiLt hdLeM
    have hTailPos : 0 < m - i.val := Nat.sub_pos_of_lt hiLtM
    have hsumIndex : i.val + (m - i.val) = m := Nat.add_sub_of_le (Nat.le_of_lt hiLtM)
    have hdecomp :
        countableKernelPower (realKernelENN K) m x x =
          ∑' y, countableKernelPower (realKernelENN K) i.val x y *
            countableKernelPower (realKernelENN K) (m - i.val) y x := by
      calc
        countableKernelPower (realKernelENN K) m x x =
            countableKernelPower (realKernelENN K) (i.val + (m - i.val)) x x := by
              rw [hsumIndex]
        _ = ∑' y, countableKernelPower (realKernelENN K) i.val x y *
              countableKernelPower (realKernelENN K) (m - i.val) y x :=
                countableKernelPower_add (realKernelENN K) i.val (m - i.val) x x
    have hsumPos : 0 < ∑' y, countableKernelPower (realKernelENN K) i.val x y *
        countableKernelPower (realKernelENN K) (m - i.val) y x := by
      rw [← hdecomp]
      exact hmENN
    obtain ⟨y, hterm⟩ := exists_pos_of_ennreal_tsum_pos_skeleton hsumPos
    have hPrefixENN : 0 < countableKernelPower (realKernelENN K) i.val x y := by
      by_contra hnot
      have hzero : countableKernelPower (realKernelENN K) i.val x y = 0 :=
        le_antisymm (not_lt.mp hnot) bot_le
      rw [hzero, zero_mul] at hterm
      exact (lt_irrefl 0 hterm)
    have hTailENN : 0 < countableKernelPower (realKernelENN K) (m - i.val) y x := by
      by_contra hnot
      have hzero : countableKernelPower (realKernelENN K) (m - i.val) y x = 0 :=
        le_antisymm (not_lt.mp hnot) bot_le
      rw [hzero, mul_zero] at hterm
      exact (lt_irrefl 0 hterm)
    have hPrefix : 0 < realKernelPower K i.val x y :=
      (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
        i.val x y).mpr hPrefixENN
    have hTail : 0 < realKernelPower K (m - i.val) y x :=
      (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
        (m - i.val) y x).mpr hTailENN
    have hTransition : i.val ∈ PositiveRealTransitionTime K x y := ⟨hiPos, hPrefix⟩
    have hres := positiveTransitionTime_remainder_eq_residueIndex
      K hK hKrow hirr x y returnTimes hReturnPositive hReturnMember
      hReturnSurjective hTransition
    have hindexVal :
        (positiveTransitionResidueIndex K hirr x y returnTimes hReturnPositive).val = i.val := by
      calc
        (positiveTransitionResidueIndex K hirr x y returnTimes hReturnPositive).val =
            i.val % d := by simpa [d] using hres.symm
        _ = i.val := Nat.mod_eq_of_lt hiLt
    have hindex :
        positiveTransitionResidueIndex K hirr x y returnTimes hReturnPositive = i := by
      apply Fin.ext
      exact hindexVal
    refine ⟨y, ?_⟩
    simpa [positiveTransitionResidueClass] using hindex

end ProSto.Markov
