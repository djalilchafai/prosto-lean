import ProSto.Markov.MetropolisIrreducibilityPath
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option linter.unusedSectionVars false

/-!
# Iterated countable kernels and finite transition sequences

Source: `ch-markov.tex`, iterated-kernel formulas at lines 304–323 and the
irreducibility criterion at lines 935–937. Composition is the countable sum
over an intermediate state, and powers start at the identity and are formed
by `P^(n+1) = P^n * P`, as displayed in the text. Real transition entries are
embedded in `ENNReal` so countable sums and positivity have their probability
meaning.

`PositiveTransitionSequence K x y n` records the source's finite sequence of
states from `x` to `y` with exactly `n` positive transitions. In particular,
the source condition `n ≥ 1` excludes the length-zero constructor even when
`x = y`. This module proves the equivalence of positive sequences and
positive iterated-kernel entries, and transfers the positive-length witness
from the proposal kernel to the Metropolis kernel. It does not prove any
kernel stochasticity beyond the assumptions stated below.
-/

open scoped ENNReal

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- Composition of two countable kernels, summing over intermediate states. -/
noncomputable def countableKernelComp
    (K L : α → α → ℝ≥0∞) (x y : α) : ℝ≥0∞ :=
  ∑' z, K x z * L z y

/-- The identity kernel at power zero, followed by right composition as in the
source's formula `P^n = P^(n-1) P`. -/
noncomputable def countableKernelPower (K : α → α → ℝ≥0∞) :
    ℕ → α → α → ℝ≥0∞
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => countableKernelComp (countableKernelPower K n) K

/-- A real kernel viewed as a nonnegative extended-real kernel. This
embedding preserves precisely the positive entries used in the path argument. -/
noncomputable def realKernelENN (K : α → α → ℝ) : α → α → ℝ≥0∞ :=
  fun x y => ENNReal.ofReal (K x y)

/-- Real-valued composition by the countable sum over intermediate states,
as in the source's matrix product formula. Its use below is accompanied by
explicit summability hypotheses. -/
noncomputable def realKernelComp
    (K L : α → α → ℝ) (x y : α) : ℝ :=
  ∑' z, K x z * L z y

/-- Real-valued kernel powers, with `P⁰ = I` and `Pⁿ = Pⁿ⁻¹ P`. -/
noncomputable def realKernelPower (K : α → α → ℝ) : ℕ → α → α → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => realKernelComp (realKernelPower K n) K

/-- For a nonnegative real kernel with summable rows of mass one, every
iterated entry remains in `[0,1]`, and the convolution defining the next
iterate is summable. This supplies the real summability hypotheses needed by
the real/ENNReal bridge. -/
theorem realKernelPower_bounds_and_convolution_summable
    (K : α → α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1) :
    (∀ n x y, 0 ≤ realKernelPower K n x y ∧
      realKernelPower K n x y ≤ 1) ∧
    (∀ n x y, Summable (fun z => realKernelPower K n x z * K z y)) := by
  have hKsum : ∀ x, Summable (K x) := by
    intro x
    by_contra hnot
    have hzero := tsum_eq_zero_of_not_summable hnot
    have hrow := hKrow x
    rw [hzero] at hrow
    norm_num at hrow
  have hKle : ∀ z y, K z y ≤ 1 := by
    intro z y
    calc
      K z y ≤ ∑' w, K z w :=
        (hKsum z).le_tsum y (by intro w hwy; exact hK z w)
      _ = 1 := hKrow z
  have hPowerNonneg : ∀ n x y, 0 ≤ realKernelPower K n x y := by
    intro n
    induction n with
    | zero =>
        intro x y
        by_cases hxy : x = y <;> simp [realKernelPower, hxy]
    | succ n ih =>
        intro x y
        change 0 ≤ ∑' z, realKernelPower K n x z * K z y
        exact tsum_nonneg fun z => mul_nonneg (ih x z) (hK z y)
  have hRows : ∀ n x, Summable (realKernelPower K n x) ∧
      ∑' y, realKernelPower K n x y = 1 := by
    intro n
    induction n with
    | zero =>
        intro x
        constructor
        · apply summable_of_hasFiniteSupport
          apply Set.Finite.subset (Set.finite_singleton x)
          intro y hy
          simp only [Function.mem_support] at hy
          simp only [Set.mem_singleton_iff]
          by_contra hxy
          have hxy' : x ≠ y := by simpa [eq_comm] using hxy
          simp [realKernelPower, hxy'] at hy
        · simp [realKernelPower]
    | succ n ih =>
        intro x
        have hDouble : Summable (fun p : α × α =>
            realKernelPower K n x p.1 * K p.1 p.2) := by
          rw [summable_prod_of_nonneg (fun p => mul_nonneg
            (hPowerNonneg n x p.1) (hK p.1 p.2))]
          constructor
          · intro z
            exact (hKsum z).mul_left (realKernelPower K n x z)
          · have hInner : ∀ z, ∑' y, realKernelPower K n x z * K z y =
                realKernelPower K n x z := by
              intro z
              rw [tsum_mul_left, hKrow z, mul_one]
            simpa [hInner] using (ih x).1
        have hMass : ∑' y, realKernelPower K (n + 1) x y = 1 := by
          change ∑' y, ∑' z, realKernelPower K n x z * K z y = 1
          rw [hDouble.tsum_comm]
          simp_rw [tsum_mul_left, hKrow, mul_one]
          exact (ih x).2
        have hTranspose : Summable (Function.uncurry
            (fun y z => realKernelPower K n x z * K z y)) := by
          change Summable (fun p : α × α =>
            realKernelPower K n x p.2 * K p.2 p.1)
          exact hDouble.prod_symm
        have hRowsNext : Summable (fun y => ∑' z,
            realKernelPower K n x z * K z y) :=
          (summable_prod_of_nonneg (fun p => mul_nonneg
            (hPowerNonneg n x p.2) (hK p.2 p.1))).mp hTranspose |>.2
        exact ⟨by change Summable (fun y => ∑' z,
          realKernelPower K n x z * K z y); exact hRowsNext, hMass⟩
  have hBounds : ∀ n x y, 0 ≤ realKernelPower K n x y ∧
      realKernelPower K n x y ≤ 1 := by
    intro n
    induction n with
    | zero =>
        intro x y
        by_cases hxy : x = y <;> simp [realKernelPower, hxy]
    | succ n ih =>
        intro x y
        have hconv : Summable (fun z => realKernelPower K n x z * K z y) := by
          apply Summable.of_nonneg_of_le
            (fun z => mul_nonneg (ih x z).1 (hK z y))
            (fun z => mul_le_of_le_one_right (ih x z).1 (hKle z y))
            (hRows n x).1
        have hnonneg : 0 ≤ realKernelPower K (n + 1) x y := by
          change 0 ≤ ∑' z, realKernelPower K n x z * K z y
          exact tsum_nonneg fun z => mul_nonneg (ih x z).1 (hK z y)
        have hle : realKernelPower K (n + 1) x y ≤ 1 := by
          change (∑' z, realKernelPower K n x z * K z y) ≤ 1
          calc
            (∑' z, realKernelPower K n x z * K z y) ≤ ∑' z, realKernelPower K n x z :=
              Summable.tsum_le_tsum
                (fun z => mul_le_of_le_one_right (ih x z).1 (hKle z y))
                hconv (hRows n x).1
            _ = 1 := (hRows n x).2
        exact ⟨hnonneg, hle⟩
  have hConvolution : ∀ n x y,
      Summable (fun z => realKernelPower K n x z * K z y) := by
    intro n x y
    exact Summable.of_nonneg_of_le
      (fun z => mul_nonneg (hBounds n x z).1 (hK z y))
      (fun z => mul_le_of_le_one_right (hBounds n x z).1 (hKle z y))
      (hRows n x).1
  exact ⟨hBounds, hConvolution⟩

private theorem realKernelPower_nonneg (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) :
    ∀ n x y, 0 ≤ realKernelPower K n x y := by
  intro n
  induction n with
  | zero =>
      intro x y
      by_cases hxy : x = y <;> simp [realKernelPower, hxy]
  | succ n ih =>
      intro x y
      change 0 ≤ ∑' z, realKernelPower K n x z * K z y
      exact tsum_nonneg fun z => mul_nonneg (ih x z) (hK z y)

/-- If the real convolution summands are nonnegative and summable at each
stage, `ENNReal.ofReal` of the real iterates equals the ENNReal iterates.
This is the explicit bridge between the course's real-valued powers and the
ENNReal representation used for countable positive sums. -/
theorem ofReal_realKernelPower_eq_countableKernelPower
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hSummable : ∀ n x y,
      Summable (fun z => realKernelPower K n x z * K z y)) :
    ∀ n x y,
      ENNReal.ofReal (realKernelPower K n x y) =
        countableKernelPower (realKernelENN K) n x y := by
  intro n
  induction n with
  | zero =>
      intro x y
      by_cases hxy : x = y <;>
        simp [realKernelPower, countableKernelPower, hxy]
  | succ n ih =>
      intro x y
      change ENNReal.ofReal (∑' z, realKernelPower K n x z * K z y) =
        ∑' z, countableKernelPower (realKernelENN K) n x z *
          ENNReal.ofReal (K z y)
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun z => mul_nonneg (realKernelPower_nonneg K hK n x z) (hK z y))
        (hSummable n x y)]
      apply tsum_congr
      intro z
      rw [ENNReal.ofReal_mul (realKernelPower_nonneg K hK n x z), ih x z]

/-- Positivity of a real-valued iterate agrees with positivity of its
ENNReal representation under nonnegativity and summability of the iterates. -/
theorem realKernelPower_pos_iff_countableKernelPower_pos
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hSummable : ∀ n x y,
      Summable (fun z => realKernelPower K n x z * K z y))
    (n : ℕ) (x y : α) :
    0 < realKernelPower K n x y ↔
      0 < countableKernelPower (realKernelENN K) n x y := by
  have hbridge := ofReal_realKernelPower_eq_countableKernelPower K hK hSummable n x y
  constructor
  · intro h
    rw [← hbridge]
    exact ENNReal.ofReal_pos.mpr h
  · intro h
    have h' : 0 < ENNReal.ofReal (realKernelPower K n x y) := by
      rw [hbridge]
      exact h
    exact ENNReal.ofReal_pos.mp h'

/-- A finite sequence of exactly `n` positive transitions. The zero-length
case is included to match `P^0 = I`; irreducibility witnesses below require
strictly positive length, as in the course. -/
inductive PositiveTransitionSequence (K : α → α → ℝ) : α → α → ℕ → Prop where
  | nil (x : α) : PositiveTransitionSequence K x x 0
  | snoc {x z y : α} {n : ℕ}
      (headPath : PositiveTransitionSequence K x z n) (hzy : 0 < K z y) :
      PositiveTransitionSequence K x y (n + 1)

/-- A positive countable sum has at least one positive summand. -/
private theorem exists_pos_of_ennreal_tsum_pos {f : α → ℝ≥0∞}
    (h : 0 < ∑' x, f x) : ∃ x, 0 < f x := by
  by_contra hnone
  have hall : ∀ x, f x = 0 := by
    intro x
    by_contra hne
    exact hnone ⟨x, pos_iff_ne_zero.mpr hne⟩
  have hzero : (∑' x, f x) = 0 := ENNReal.tsum_eq_zero.mpr hall
  rw [hzero] at h
  exact (lt_irrefl 0 h)

/-- Every positive finite transition sequence yields a positive entry of the
iterated kernel at exactly the same power. -/
theorem iterate_pos_of_positive_transition_sequence
    (K : α → α → ℝ) {x y : α} {n : ℕ}
    (hpath : PositiveTransitionSequence K x y n) :
    0 < countableKernelPower (realKernelENN K) n x y := by
  induction hpath with
  | nil => simp [countableKernelPower]
  | @snoc x y n z hzy ih =>
      change 0 < ∑' w, countableKernelPower (realKernelENN K) n _ w *
        ENNReal.ofReal (K w y)
      have hterm : 0 < countableKernelPower (realKernelENN K) n _ x *
          ENNReal.ofReal (K x y) :=
        ENNReal.mul_pos (ne_of_gt ih) (ne_of_gt (ENNReal.ofReal_pos.mpr hzy))
      exact lt_of_lt_of_le hterm
        (ENNReal.le_tsum (f := fun w => countableKernelPower (realKernelENN K) n _ w *
          ENNReal.ofReal (K w y)) x)

/-- Conversely, positivity of the `n`-step iterated kernel produces a
positive-transition sequence with exactly `n` transitions. -/
theorem positive_transition_sequence_of_iterate_pos
    (K : α → α → ℝ) (n : ℕ) (x y : α)
    (h : 0 < countableKernelPower (realKernelENN K) n x y) :
    PositiveTransitionSequence K x y n := by
  induction n generalizing x y with
  | zero =>
      by_cases hxy : x = y
      · subst y
        exact .nil x
      · simp [countableKernelPower, hxy] at h
  | succ n ih =>
      change 0 < ∑' z, countableKernelPower (realKernelENN K) n x z *
        ENNReal.ofReal (K z y) at h
      obtain ⟨z, hz⟩ := exists_pos_of_ennreal_tsum_pos h
      have hTailne : countableKernelPower (realKernelENN K) n x z ≠ 0 := by
        intro hz0
        have hzero : countableKernelPower (realKernelENN K) n x z *
            ENNReal.ofReal (K z y) = 0 := by
          rw [hz0, zero_mul]
        exact (ne_of_gt hz) hzero
      have hKne : ENNReal.ofReal (K z y) ≠ 0 := by
        intro hz0
        have hzero : countableKernelPower (realKernelENN K) n x z *
            ENNReal.ofReal (K z y) = 0 := by
          rw [hz0, mul_zero]
        exact (ne_of_gt hz) hzero
      have hK : 0 < K z y := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hKne)
      have hTail : 0 < countableKernelPower (realKernelENN K) n x z :=
        pos_iff_ne_zero.mpr hTailne
      exact .snoc (ih x z hTail) hK

/-- In the ENNReal representation, a positive-time iterated-kernel witness is
equivalent to a positive-transition sequence of the same positive length. -/
theorem ennreal_iterate_criterion_iff_positive_sequence
    (K : α → α → ℝ) (x y : α) :
    (∃ n : ℕ, 1 ≤ n ∧
      0 < countableKernelPower (realKernelENN K) n x y) ↔
    (∃ n : ℕ, 1 ≤ n ∧ PositiveTransitionSequence K x y n) := by
  constructor
  · rintro ⟨n, hn, hpow⟩
    exact ⟨n, hn, positive_transition_sequence_of_iterate_pos K n x y hpow⟩
  · rintro ⟨n, hn, hpath⟩
    exact ⟨n, hn, iterate_pos_of_positive_transition_sequence K hpath⟩

/-- For real-valued nonnegative kernels with summable convolution rows, the
course's real-power criterion is equivalent to the existence of a positive
transition sequence of positive length. This is the real/ENNReal bridge needed
to read the sequence criterion as the source's `P^n(x,y)>0`. -/
theorem real_iterate_criterion_iff_positive_sequence
    (K : α → α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hSummable : ∀ n x y,
      Summable (fun z => realKernelPower K n x z * K z y)) (x y : α) :
    (∃ n : ℕ, 1 ≤ n ∧ 0 < realKernelPower K n x y) ↔
      (∃ n : ℕ, 1 ≤ n ∧ PositiveTransitionSequence K x y n) := by
  constructor
  · rintro ⟨n, hn, hpos⟩
    exact ⟨n, hn,
      positive_transition_sequence_of_iterate_pos K n x y
        ((realKernelPower_pos_iff_countableKernelPower_pos K hK hSummable n x y).mp hpos)⟩
  · rintro ⟨n, hn, hpath⟩
    exact ⟨n, hn,
      (realKernelPower_pos_iff_countableKernelPower_pos K hK hSummable n x y).mpr
        (iterate_pos_of_positive_transition_sequence K hpath)⟩

/-- Each positive proposal transition is positive for the Metropolis kernel.
Off the diagonal this is the skeleton identity; on the diagonal it is the
holding-probability bound. -/
private theorem mh_positive_of_proposal
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    {x y : α} (hxy : 0 < R x y) :
    0 < mhHastingsEntry μ R x y := by
  by_cases heq : x = y
  · subst y
    exact lt_of_lt_of_le hxy
      (metropolis_diagonal_ge_proposal μ R hμ hR_nonneg hR_row_sum x)
  · exact (metropolis_off_diagonal_support_iff μ R hμ hR_nonneg
      hR_support x y heq).2 hxy

/-- Transfer an exactly `n`-step positive proposal sequence to the
Metropolis kernel, preserving its positive length and endpoints. -/
theorem metropolis_sequence_of_proposal_sequence
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    {x y : α} {n : ℕ} (hpath : PositiveTransitionSequence R x y n) :
    PositiveTransitionSequence (mhHastingsEntry μ R) x y n := by
  induction hpath with
  | nil => exact .nil _
  | @snoc x y n z hzy ih =>
      exact .snoc ih
        (mh_positive_of_proposal μ R hμ hR_nonneg hR_row_sum hR_support hzy)

/-- Transfer of a positive-time witness in the ENNReal representation. The
source's real-valued version is stated separately below. -/
theorem metropolis_ennreal_iterate_witness_of_proposal_ennreal_witness
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    (x y : α)
    (hRirr : ∃ n : ℕ, 1 ≤ n ∧
      0 < countableKernelPower (realKernelENN R) n x y) :
    ∃ n : ℕ, 1 ≤ n ∧
      0 < countableKernelPower (realKernelENN (mhHastingsEntry μ R)) n x y := by
  obtain ⟨n, hn, hRpow⟩ := hRirr
  have hRpath : PositiveTransitionSequence R x y n :=
    positive_transition_sequence_of_iterate_pos R n x y hRpow
  have hPpath := metropolis_sequence_of_proposal_sequence μ R hμ hR_nonneg
    hR_row_sum hR_support hRpath
  exact ⟨n, hn, iterate_pos_of_positive_transition_sequence
    (mhHastingsEntry μ R) hPpath⟩

/-- Off the diagonal, the Metropolis entry is nonnegative and no larger than
the proposal entry, exactly the estimate used in item (i) of `mhP`. -/
theorem mhHastingsEntry_offDiagonal_bounds
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x) (hR_nonneg : ∀ x y, 0 ≤ R x y)
    {x y : α} (hxy : x ≠ y) :
    0 ≤ mhHastingsEntry μ R x y ∧ mhHastingsEntry μ R x y ≤ R x y := by
  have hAcceptance := metropolisAcceptance_bounds
    (μ x) (μ y) (R x y) (R y x) (hμ x) (hμ y).le
    (hR_nonneg x y) (hR_nonneg y x)
  have hAlpha : 0 ≤ mhAcceptance (μ x) (μ y) (R x y) (R y x) ∧
      mhAcceptance (μ x) (μ y) (R x y) (R y x) ≤ 1 := by
    simpa [mhAcceptance, metropolisAcceptance] using hAcceptance
  have hEntry : mhHastingsEntry μ R x y =
      R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
    simp [mhHastingsEntry, hxy]
  rw [hEntry]
  exact ⟨mul_nonneg (hR_nonneg x y) hAlpha.1,
    mul_le_of_le_one_right (hR_nonneg x y) hAlpha.2⟩

/-- The real-valued Metropolis entry is a stochastic kernel, proving item (i)
of `mhP` for the entries used here. Off the diagonal, the acceptance bound
gives `0 ≤ P(x,y) ≤ R(x,y)`; the diagonal is the complement of those accepted
off-diagonal masses. -/
theorem mhHastingsEntry_stochastic_row
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (x : α) :
    (∀ y, 0 ≤ mhHastingsEntry μ R x y) ∧
      Summable (mhHastingsEntry μ R x) ∧
      (∑' y, mhHastingsEntry μ R x y = 1) := by
  have hR_summable : ∀ x, Summable (R x) := by
    intro x
    by_contra hnot
    have hzero := tsum_eq_zero_of_not_summable hnot
    have hrow := hR_row_sum x
    rw [hzero] at hrow
    norm_num at hrow
  let p : α → ℝ := mhOffDiagonalEntry μ R x
  let r : α → ℝ := fun y => if y = x then 0 else R x y
  have hp_bounds (y : α) : 0 ≤ p y ∧ p y ≤ r y := by
    by_cases hy : y = x
    · simp [p, r, mhOffDiagonalEntry, hy]
    · have hAcceptance := metropolisAcceptance_bounds
        (μ x) (μ y) (R x y) (R y x) (hμ x) (hμ y).le
        (hR_nonneg x y) (hR_nonneg y x)
      have hAlpha : 0 ≤ mhAcceptance (μ x) (μ y) (R x y) (R y x) ∧
          mhAcceptance (μ x) (μ y) (R x y) (R y x) ≤ 1 := by
        simpa [mhAcceptance, metropolisAcceptance] using hAcceptance
      have hp : p y = R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
        simp [p, mhOffDiagonalEntry, Ne.symm hy]
      rw [hp]
      constructor
      · exact mul_nonneg (hR_nonneg x y) hAlpha.1
      · simp [r, hy]
        exact mul_le_of_le_one_right (hR_nonneg x y) hAlpha.2
  have hr_nonneg : ∀ y, 0 ≤ r y := by
    intro y
    by_cases hy : y = x
    · subst y
      simp [r]
    · simp [r, hy, hR_nonneg x y]
  have hr_summable : Summable r :=
    Summable.of_nonneg_of_le hr_nonneg (fun y => by
      by_cases hy : y = x
      · subst y
        simp [r, hR_nonneg x x]
      · simp [r, hy]) (hR_summable x)
  have hp_summable : Summable p :=
    Summable.of_nonneg_of_le (fun y => (hp_bounds y).1)
      (fun y => (hp_bounds y).2) hr_summable
  have hp_le_r : ∑' y, p y ≤ ∑' y, r y :=
    Summable.tsum_le_tsum (fun y => (hp_bounds y).2) hp_summable hr_summable
  have hRsplit := (hR_summable x).tsum_eq_add_tsum_ite x
  have hRrow : 1 = R x x + ∑' y, r y := by
    calc
      1 = ∑' y, R x y := (hR_row_sum x).symm
      _ = R x x + ∑' y, if y = x then 0 else R x y := hRsplit
      _ = R x x + ∑' y, r y := by rfl
  have hp_le_one : ∑' y, p y ≤ 1 := by
    have hsum_le : ∑' y, p y ≤ R x x + ∑' y, r y := by
      rw [← hRrow]
      exact hp_le_r.trans (by linarith [hR_nonneg x x])
    linarith [hsum_le, hR_nonneg x x]
  have hPdiag : mhHastingsEntry μ R x x = 1 - ∑' y, p y := by
    simp [mhHastingsEntry, p, mhOffDiagonalEntry]
  have hProw : (fun y => mhHastingsEntry μ R x y) =
      Function.update p x (mhHastingsEntry μ R x x) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp
    · simp [Function.update, hy, p, mhOffDiagonalEntry,
        mhHastingsEntry, Ne.symm hy]
  have hP_summable : Summable (mhHastingsEntry μ R x) := by
    change Summable (fun y => mhHastingsEntry μ R x y)
    rw [hProw]
    exact hp_summable.update x (mhHastingsEntry μ R x x)
  have hPsplit := hP_summable.tsum_eq_add_tsum_ite x
  have hOffEq : (∑' y, if y = x then 0 else mhHastingsEntry μ R x y) =
      ∑' y, p y := by
    apply tsum_congr
    intro y
    by_cases hy : y = x
    · simp [p, mhOffDiagonalEntry, hy]
    · simp [p, mhOffDiagonalEntry, mhHastingsEntry, hy, Ne.symm hy]
  have hRowSum : ∑' y, mhHastingsEntry μ R x y = 1 := by
    calc
      ∑' y, mhHastingsEntry μ R x y =
          mhHastingsEntry μ R x x +
            ∑' y, if y = x then 0 else mhHastingsEntry μ R x y := hPsplit
      _ = (1 - ∑' y, p y) + ∑' y, p y := by rw [hPdiag, hOffEq]
      _ = 1 := tsub_add_cancel_of_le hp_le_one
  have hP_nonneg : ∀ y, 0 ≤ mhHastingsEntry μ R x y := by
    intro y
    by_cases hy : y = x
    · subst y
      rw [hPdiag]
      exact sub_nonneg.mpr hp_le_one
    · have hEq : mhHastingsEntry μ R x y = p y := by
        simp [p, mhOffDiagonalEntry, mhHastingsEntry, Ne.symm hy]
      rw [hEq]
      exact (hp_bounds y).1
  exact ⟨hP_nonneg, hP_summable, hRowSum⟩

/-- The source's real-valued Metropolis irreducibility witness transfers with
the same positive integer `n`. The proposal assumptions in `mhP` imply that
both real kernels have summable convolution rows, as established by the
stochastic-row lemma and the general iterate bound above. -/
theorem metropolis_real_iterate_witness_of_proposal_real_iterate_witness
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    (x y : α)
    (hRirr : ∃ n : ℕ, 1 ≤ n ∧ 0 < realKernelPower R n x y) :
    ∃ n : ℕ, 1 ≤ n ∧
      0 < realKernelPower (mhHastingsEntry μ R) n x y := by
  have hP_nonneg : ∀ a b, 0 ≤ mhHastingsEntry μ R a b := by
    intro a b
    exact (mhHastingsEntry_stochastic_row μ R hμ hR_nonneg hR_row_sum a).1 b
  have hRiter := realKernelPower_bounds_and_convolution_summable R hR_nonneg hR_row_sum
  have hRSummable := hRiter.2
  have hP_row_sum : ∀ a, ∑' b, mhHastingsEntry μ R a b = 1 := by
    intro a
    exact (mhHastingsEntry_stochastic_row μ R hμ hR_nonneg hR_row_sum a).2.2
  have hPiter := realKernelPower_bounds_and_convolution_summable
    (mhHastingsEntry μ R) hP_nonneg hP_row_sum
  have hPSummable := hPiter.2
  obtain ⟨n, hn, hRpower⟩ := hRirr
  have hRenn : 0 < countableKernelPower (realKernelENN R) n x y :=
    (realKernelPower_pos_iff_countableKernelPower_pos R hR_nonneg
      hRSummable n x y).mp hRpower
  have hRpath := positive_transition_sequence_of_iterate_pos R n x y hRenn
  have hPpath := metropolis_sequence_of_proposal_sequence μ R hμ hR_nonneg
    hR_row_sum hR_support hRpath
  have hPenn := iterate_pos_of_positive_transition_sequence
    (mhHastingsEntry μ R) hPpath
  have hPpower : 0 < realKernelPower (mhHastingsEntry μ R) n x y :=
    (realKernelPower_pos_iff_countableKernelPower_pos
      (mhHastingsEntry μ R) hP_nonneg hPSummable n x y).mpr hPenn
  exact ⟨n, hn, hPpower⟩

end ProSto.Markov
