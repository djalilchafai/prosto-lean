import ProSto.Markov.DermanGeometricResetMass
import ProSto.Markov.NaturalPositivePaths

/-!
# The source Derman kernel has no source invariant measure

Source: `ch-markov.tex:mesloisinv`, Derman example 1689–1705. The explicit
upward probabilities `p_(n+1)=1-2^(-(n+2))` satisfy the source positive-product
condition, proved separately. The invariant equation gives μ(1)=μ(0), the
positive-coordinate product recursion, and the reset balance at zero.
Finite telescoping leaves the positive terminal mass, bounded below by
μ(1)/2 using the verified upward product bound. Passing to the increasing
reset sum contradicts the source balance at a positive finite μ(1).
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

def dermanKernel : ℕ → ℕ → ℝ≥0∞
  | 0, y => if y = 1 then 1 else 0
  | n + 1, y => (if y = n + 2 then (dermanUpMass n : ℝ≥0∞) else 0) +
      (if y = 0 then (dermanResetMass n : ℝ≥0∞) else 0)

theorem dermanKernel_row_sum : ∀ x, ∑' y, dermanKernel x y = 1 := by
  intro x
  cases x with
  | zero => simp [dermanKernel]
  | succ n =>
    change (∑' y, ((if y = n + 2 then (dermanUpMass n : ℝ≥0∞) else 0) +
      (if y = 0 then (dermanResetMass n : ℝ≥0∞) else 0))) = 1
    rw [ENNReal.tsum_add]
    simp only [tsum_ite_eq]
    rw [← ENNReal.coe_add]
    exact_mod_cast (tsub_add_cancel_of_le (dermanResetMass_pos_lt_one n).2.le)

theorem dermanKernel_irreducible :
    ∀ x y : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower dermanKernel n x y := by
  apply naturalResetUpward_irreducible
  · intro x
    cases x with
    | zero => simp [dermanKernel]
    | succ n => simpa [dermanKernel] using ENNReal.coe_pos.mpr (dermanUpMass_pos_lt_one n).1
  · intro x hx
    cases x with
    | zero => omega
    | succ n => simpa [dermanKernel] using ENNReal.coe_pos.mpr (dermanResetMass_pos_lt_one n).1

/-- The source balance at state 1: only state 0 can lead there. -/
theorem dermanInvariant_one_eq_zero (μ : ℕ → ℝ≥0∞) (hμ : InvariantENNWeight dermanKernel μ) :
    μ 1 = μ 0 := by
  have hcol (x : ℕ) : dermanKernel x 1 = if x = 0 then 1 else 0 := by
    cases x with
    | zero => simp [dermanKernel]
    | succ n => simp [dermanKernel]
  have h := hμ 1
  simp_rw [hcol, ite_mul, one_mul, zero_mul] at h
  simpa only [tsum_ite_eq] using h.symm

/-- The source positive-state recursion, with one incoming predecessor. -/
theorem dermanInvariant_succ_recursion (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight dermanKernel μ) (n : ℕ) :
    μ (n + 2) = (dermanUpMass n : ℝ≥0∞) * μ (n + 1) := by
  have hcol (x : ℕ) : dermanKernel x (n + 2) =
      if x = n + 1 then (dermanUpMass n : ℝ≥0∞) else 0 := by
    cases x with
    | zero => simp [dermanKernel, show n + 2 ≠ (1 : ℕ) by omega]
    | succ k =>
      by_cases hk : k = n
      · subst k; simp [dermanKernel]
      · simp [dermanKernel, hk, Ne.symm hk]
  have h := hμ (n + 2)
  simp_rw [hcol, ite_mul, zero_mul] at h
  simpa only [tsum_ite_eq] using h.symm

/-- Iteration recovers the source finite upward-product formula. -/
theorem dermanInvariant_product (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight dermanKernel μ) (n : ℕ) :
    μ (n + 1) = μ 1 * ∏ k ∈ Finset.range n, (dermanUpMass k : ℝ≥0∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, dermanInvariant_succ_recursion μ hμ n,
      ih, Finset.prod_range_succ]
    ac_rfl

/-- The source reset balance equation at zero. -/
theorem dermanInvariant_reset_balance (μ : ℕ → ℝ≥0∞) (hμ : InvariantENNWeight dermanKernel μ) :
    μ 0 = ∑' n : ℕ, (dermanResetMass n : ℝ≥0∞) * μ (n + 1) := by
  have h := hμ 0
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  simpa [dermanKernel] using h.symm

/-- Source coordinate masses decrease along the upward branch. -/
theorem dermanInvariant_coord_le_one (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight dermanKernel μ) (n : ℕ) : μ (n + 1) ≤ μ 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, dermanInvariant_succ_recursion μ hμ n]
    have hp : (dermanUpMass n : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (dermanUpMass_pos_lt_one n).2.le
    calc
      (dermanUpMass n : ℝ≥0∞) * μ (n + 1) ≤ 1 * μ (n + 1) := mul_le_mul_left hp _
      _ ≤ μ 1 := by simpa using ih

/-- Finite telescoping of the source reset balance retains the terminal
mass; it is the finite form of μ(1)−lim μ(n) in the course. -/
theorem dermanInvariant_finite_balance (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight dermanKernel μ) (n : ℕ) :
    μ (n + 1) + (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) = μ 1 := by
  have hsplit (k : ℕ) : μ (k + 2) + (dermanResetMass k : ℝ≥0∞) * μ (k + 1) = μ (k + 1) := by
    rw [dermanInvariant_succ_recursion μ hμ k, ← add_mul, ← ENNReal.coe_add]
    have hmass : dermanUpMass k + dermanResetMass k = 1 :=
      tsub_add_cancel_of_le (dermanResetMass_pos_lt_one k).2.le
    rw [hmass]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      μ (n + 1 + 1) + ((∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) +
          (dermanResetMass n : ℝ≥0∞) * μ (n + 1)) =
          (μ (n + 2) + (dermanResetMass n : ℝ≥0∞) * μ (n + 1)) +
            (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) := by
        rw [show n + 1 + 1 = n + 2 by omega]
        ac_rfl
      _ = μ (n + 1) + (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) := by rw [hsplit]
      _ = μ 1 := ih

/-- No finite-singleton nonzero invariant weight exists, with exactly the
chapter's source measure convention. The proof follows the source product
recursion, finite balance telescoping, and positive terminal-mass obstruction. -/
theorem dermanKernel_no_sourceInvariantMeasure :
    ¬ ∃ μ : ℕ → ℝ≥0∞, InvariantENNWeight dermanKernel μ ∧
      (∀ y, μ y ≠ ⊤) ∧ ∃ z, 0 < μ z := by
  rintro ⟨μ, hμ, hfinite, hnonzero⟩
  have hpos := invariantENNWeight_pos_of_irreducible dermanKernel μ hμ hnonzero dermanKernel_irreducible 1
  have hlower (n : ℕ) : ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 ≤ μ (n + 1) := by
    rw [dermanInvariant_product μ hμ n]
    calc
      ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 = μ 1 * ((1 / 2 : NNReal) : ℝ≥0∞) := mul_comm _ _
      _ ≤ μ 1 * ∏ k ∈ Finset.range n, (dermanUpMass k : ℝ≥0∞) :=
        mul_le_mul_right (dermanUpMass_finprod_lower (Finset.range n)) _
  have hpartial (n : ℕ) : ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 +
      (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) ≤ μ 1 := by
    calc
      ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 +
          (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) ≤
          μ (n + 1) + (∑ k ∈ Finset.range n, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) :=
        add_le_add_left (hlower n) _
      _ = μ 1 := dermanInvariant_finite_balance μ hμ n
  have hbound : ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 +
      (∑' k : ℕ, (dermanResetMass k : ℝ≥0∞) * μ (k + 1)) ≤ μ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    exact iSup_le hpartial
  rw [← dermanInvariant_reset_balance μ hμ, ← dermanInvariant_one_eq_zero μ hμ] at hbound
  have hterm : 0 < ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 :=
    ENNReal.mul_pos (by norm_num) (ne_of_gt hpos)
  have hlt : μ 1 < ((1 / 2 : NNReal) : ℝ≥0∞) * μ 1 + μ 1 := by
    simpa only [add_comm] using ENNReal.lt_add_right (a := μ 1) (hfinite 1) (ne_of_gt hterm)
  exact (not_le_of_gt hlt) hbound

/-- The actual irreducible Derman chain is transient: recurrence would
construct the source invariant occupation measure, contradicting its absence. -/
theorem dermanKernel_transient : CanonicalKernelTransient dermanKernel dermanKernel_row_sum := by
  intro x
  by_contra hnot
  have hrho : canonicalReturnProbability dermanKernel dermanKernel_row_sum x x = 1 :=
    le_antisymm (canonicalReturnProbability_le_one _ _ x x) (le_of_not_gt hnot)
  have hrec := (canonical_recurrentAt_iff_returnProbability_eq_one _ _ x).mpr hrho
  obtain ⟨hR, hfinite, hnonzero⟩ := recurrentOccupation_sourceInvariantMeasure
    dermanKernel dermanKernel_row_sum dermanKernel_irreducible x hrec
  exact dermanKernel_no_sourceInvariantMeasure ⟨_, hR, hfinite, hnonzero⟩

/-- Explicit source dimension-zero invariant-cone witness. -/
theorem transient_invariantCone_empty :
    CanonicalKernelTransient dermanKernel dermanKernel_row_sum ∧
      (∀ x y : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower dermanKernel n x y) ∧
      (0 < ∏' n : ℕ, (dermanUpMass n : ℝ≥0∞)) ∧
      (¬ ∃ μ : ℕ → ℝ≥0∞, InvariantENNWeight dermanKernel μ ∧
        (∀ y, μ y ≠ ⊤) ∧ ∃ z, 0 < μ z) := by
  exact ⟨dermanKernel_transient, dermanKernel_irreducible,
    dermanUpMass_tprod_positive, dermanKernel_no_sourceInvariantMeasure⟩

end ProSto.Markov
