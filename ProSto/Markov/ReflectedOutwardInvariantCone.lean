import ProSto.Markov.NaturalPositivePaths
import ProSto.Markov.SuperharmonicDefectGreenBound
import ProSto.Markov.IrreducibleRecurrenceClassification

/-!
# Supplementary transient invariant-cone witness of dimension one

The source `inv-irr` asserts the possibility of dimension one in the transient
case, without specifying that witness in `mesloisinv`. This is an explicitly
supplementary outward reflected walk on ℕ: upward probability 2/3, downward
probability 1/3, reflected as a self-loop at zero. Boundary balance forces the
unique invariant ray 2^n. The bounded harmonic function h(n)=2^-n has a strict
positive defect at zero, giving finite diagonal Green potential and hence
actual transience. This supplements, rather than replaces, the source's
Derman and biased-integer examples.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

def outwardUpMass : NNReal := 2 / 3
def outwardDownMass : NNReal := 1 / 3

def reflectedOutwardKernel (x y : ℕ) : ℝ≥0∞ :=
  (if y = x + 1 then (outwardUpMass : ℝ≥0∞) else 0) +
    (if x = 0 ∧ y = 0 then (outwardDownMass : ℝ≥0∞) else 0) +
    (if x = y + 1 then (outwardDownMass : ℝ≥0∞) else 0)

def reflectedOutwardWeight (n : ℕ) : ℝ≥0∞ := ((2 : NNReal) ^ n : NNReal)
def reflectedOutwardHarmonic (n : ℕ) : ℝ≥0∞ := ((1 / 2 : NNReal) ^ n : NNReal)

private theorem outwardMass_sum : (outwardDownMass : ℝ≥0∞) + outwardUpMass = 1 := by
  norm_cast
  norm_num [outwardDownMass, outwardUpMass]

private theorem outwardMass_ratio : (outwardUpMass : ℝ≥0∞) = (outwardDownMass : ℝ≥0∞) * 2 := by
  norm_cast
  norm_num [outwardDownMass, outwardUpMass]

theorem reflectedOutwardKernel_row_sum : ∀ x, ∑' y, reflectedOutwardKernel x y = 1 := by
  intro x
  cases x with
  | zero =>
    simp [reflectedOutwardKernel, ENNReal.tsum_add]
    norm_cast
    norm_num [outwardUpMass, outwardDownMass]
  | succ n =>
    simp [reflectedOutwardKernel, ENNReal.tsum_add]
    norm_cast
    norm_num [outwardUpMass, outwardDownMass]

theorem reflectedOutwardKernel_action_zero (μ : ℕ → ℝ≥0∞) :
    (∑' x, reflectedOutwardKernel x 0 * μ x) =
      (outwardDownMass : ℝ≥0∞) * μ 0 + (outwardDownMass : ℝ≥0∞) * μ 1 := by
  simp [reflectedOutwardKernel, add_mul, ite_mul, ENNReal.tsum_add]

theorem reflectedOutwardKernel_action_succ (μ : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' x, reflectedOutwardKernel x (n + 1) * μ x) =
      (outwardUpMass : ℝ≥0∞) * μ n + (outwardDownMass : ℝ≥0∞) * μ (n + 2) := by
  simp [reflectedOutwardKernel, add_mul, ite_mul, ENNReal.tsum_add]

theorem reflectedOutwardKernel_rowAction_zero (f : ℕ → ℝ≥0∞) :
    (∑' y, reflectedOutwardKernel 0 y * f y) =
      (outwardUpMass : ℝ≥0∞) * f 1 + (outwardDownMass : ℝ≥0∞) * f 0 := by
  simp [reflectedOutwardKernel, add_mul, ite_mul, ENNReal.tsum_add]

theorem reflectedOutwardKernel_rowAction_succ (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' y, reflectedOutwardKernel (n + 1) y * f y) =
      (outwardUpMass : ℝ≥0∞) * f (n + 2) + (outwardDownMass : ℝ≥0∞) * f n := by
  simp [reflectedOutwardKernel, add_mul, ite_mul, ENNReal.tsum_add]

theorem reflectedOutwardKernel_irreducible :
    ∀ x y : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower reflectedOutwardKernel n x y := by
  apply naturalNearestNeighbor_irreducible
  · intro n
    simp [reflectedOutwardKernel, outwardUpMass, outwardDownMass]
  · intro n
    simp [reflectedOutwardKernel, outwardUpMass, outwardDownMass]

theorem reflectedOutwardWeight_pos_finite (n : ℕ) :
    0 < reflectedOutwardWeight n ∧ reflectedOutwardWeight n ≠ ⊤ := by
  exact ⟨ENNReal.coe_pos.mpr (pow_pos (by norm_num) _), ENNReal.coe_ne_top⟩

theorem reflectedOutwardWeight_invariant : InvariantENNWeight reflectedOutwardKernel reflectedOutwardWeight := by
  intro y
  cases y with
  | zero =>
    rw [reflectedOutwardKernel_action_zero]
    unfold reflectedOutwardWeight
    norm_cast
    norm_num [outwardUpMass, outwardDownMass]
  | succ n =>
    rw [reflectedOutwardKernel_action_succ]
    unfold reflectedOutwardWeight
    norm_cast
    simp only [pow_succ]
    norm_num [outwardUpMass, outwardDownMass]
    field_simp
    ring

/-- Boundary balance and the interior balance recurrence force constant
edge flux, zero at the reflected boundary. -/
theorem reflectedOutwardInvariant_edge_flux (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight reflectedOutwardKernel μ) (hfinite : ∀ y, μ y ≠ ⊤) (n : ℕ) :
    (outwardDownMass : ℝ≥0∞) * μ (n + 1) = (outwardUpMass : ℝ≥0∞) * μ n := by
  have hdecomp (y : ℕ) : μ y = (outwardDownMass : ℝ≥0∞) * μ y + (outwardUpMass : ℝ≥0∞) * μ y := by
    rw [← add_mul, outwardMass_sum, one_mul]
  induction n with
  | zero =>
    have hbalance := hμ 0
    rw [reflectedOutwardKernel_action_zero] at hbalance
    apply (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite 0))).mp
    exact hbalance.trans (hdecomp 0)
  | succ n ih =>
    have hbalance := hμ (n + 1)
    rw [reflectedOutwardKernel_action_succ] at hbalance
    apply (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite n))).mp
    calc
      (outwardUpMass : ℝ≥0∞) * μ n + (outwardDownMass : ℝ≥0∞) * μ (n + 2) = μ (n + 1) := hbalance
      _ = (outwardDownMass : ℝ≥0∞) * μ (n + 1) + (outwardUpMass : ℝ≥0∞) * μ (n + 1) := hdecomp _
      _ = (outwardUpMass : ℝ≥0∞) * μ n + (outwardUpMass : ℝ≥0∞) * μ (n + 1) := by rw [ih]

/-- Every source invariant measure is a multiple of 2^n; no occupation or
return identity is assumed in this direct balance-equation classification. -/
theorem reflectedOutwardInvariant_proportional (μ : ℕ → ℝ≥0∞)
    (hμ : InvariantENNWeight reflectedOutwardKernel μ) (hfinite : ∀ y, μ y ≠ ⊤) :
    ∀ n, μ n = μ 0 * reflectedOutwardWeight n := by
  have hnext (n : ℕ) : μ (n + 1) = 2 * μ n := by
    apply (ENNReal.mul_right_inj (a := (outwardDownMass : ℝ≥0∞))
      (by norm_num [outwardDownMass]) ENNReal.coe_ne_top).mp
    rw [reflectedOutwardInvariant_edge_flux μ hμ hfinite n, ← mul_assoc, ← outwardMass_ratio]
  intro n
  induction n with
  | zero => simp [reflectedOutwardWeight]
  | succ n ih =>
    rw [hnext n, ih]
    simp only [reflectedOutwardWeight, ENNReal.coe_pow, pow_succ]
    ac_rfl

/-- h(n)=2^-n is harmonic off zero and has defect 1/3 at zero. -/
theorem reflectedOutward_harmonic_defect (x : ℕ) :
    (∑' y, reflectedOutwardKernel x y * reflectedOutwardHarmonic y) +
      (if x = 0 then (outwardDownMass : ℝ≥0∞) else 0) = reflectedOutwardHarmonic x := by
  cases x with
  | zero =>
    rw [reflectedOutwardKernel_rowAction_zero]
    simp only [ite_true]
    unfold reflectedOutwardHarmonic
    norm_cast
    norm_num [outwardUpMass, outwardDownMass]
  | succ n =>
    rw [reflectedOutwardKernel_rowAction_succ]
    simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false, add_zero]
    unfold reflectedOutwardHarmonic
    norm_cast
    simp only [pow_succ]
    norm_num [outwardUpMass, outwardDownMass]
    field_simp
    ring

/-- Actual transience follows from the explicitly computed superharmonic
Green bound, then irreducible communication, without assuming it as a premise. -/
theorem reflectedOutwardKernel_transient :
    CanonicalKernelTransient reflectedOutwardKernel reflectedOutwardKernel_row_sum := by
  have hgreen := kernelGreen_diag_finite_of_strict_harmonic_defect reflectedOutwardKernel
    reflectedOutwardHarmonic 0 (outwardDownMass : ℝ≥0∞)
    (by norm_num [outwardDownMass]) ENNReal.coe_ne_top reflectedOutward_harmonic_defect
  have hrho := canonicalReturnProbability_lt_one_of_green_diag_finite reflectedOutwardKernel
    reflectedOutwardKernel_row_sum 0 hgreen
  exact irreducible_transient_of_transient_state reflectedOutwardKernel reflectedOutwardKernel_row_sum
    reflectedOutwardKernel_irreducible 0 hrho

/-- Explicit supplementary witness for the one-dimensional invariant cone
in the transient irreducible case. -/
theorem transient_invariantCone_one_ray :
    CanonicalKernelTransient reflectedOutwardKernel reflectedOutwardKernel_row_sum ∧
      (∀ x y : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower reflectedOutwardKernel n x y) ∧
      InvariantENNWeight reflectedOutwardKernel reflectedOutwardWeight ∧
      (∀ n, 0 < reflectedOutwardWeight n ∧ reflectedOutwardWeight n ≠ ⊤) ∧
      (∀ μ : ℕ → ℝ≥0∞, InvariantENNWeight reflectedOutwardKernel μ → (∀ y, μ y ≠ ⊤) →
        (∃ z, 0 < μ z) → ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ n, μ n = c * reflectedOutwardWeight n) := by
  refine ⟨reflectedOutwardKernel_transient, reflectedOutwardKernel_irreducible,
    reflectedOutwardWeight_invariant, reflectedOutwardWeight_pos_finite, ?_⟩
  intro μ hμ hfinite hnonzero
  exact ⟨μ 0, invariantENNWeight_pos_of_irreducible reflectedOutwardKernel μ hμ hnonzero
    reflectedOutwardKernel_irreducible 0, hfinite 0, reflectedOutwardInvariant_proportional μ hμ hfinite⟩

/-- Exact source-cone classification: precisely all positive finite scalar
multiples of the explicit weight, including the converse construction. -/
theorem reflectedOutward_sourceInvariant_iff_positive_multiple (μ : ℕ → ℝ≥0∞) :
    (InvariantENNWeight reflectedOutwardKernel μ ∧ (∀ y, μ y ≠ ⊤) ∧ ∃ z, 0 < μ z) ↔
      ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ n, μ n = c * reflectedOutwardWeight n := by
  constructor
  · rintro ⟨hμ, hfinite, hnonzero⟩
    exact transient_invariantCone_one_ray.2.2.2.2 μ hμ hfinite hnonzero
  · rintro ⟨c, hcpos, hcfinite, hc⟩
    have hμeq : μ = fun n => c * reflectedOutwardWeight n := funext hc
    rw [hμeq]
    refine ⟨?_, fun n => ENNReal.mul_ne_top hcfinite (reflectedOutwardWeight_pos_finite n).2,
      ⟨0, by simpa [reflectedOutwardWeight] using hcpos⟩⟩
    intro y
    calc
      (∑' x, reflectedOutwardKernel x y * (c * reflectedOutwardWeight x)) =
          c * ∑' x, reflectedOutwardKernel x y * reflectedOutwardWeight x := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        ac_rfl
      _ = c * reflectedOutwardWeight y := by rw [reflectedOutwardWeight_invariant y]

end ProSto.Markov
