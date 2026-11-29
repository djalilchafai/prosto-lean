import ProSto.Markov.IntegerNearestNeighborIrreducibility
import ProSto.Markov.IrreducibleRecurrenceClassification

/-!
# More than one invariant ray for the source biased integer walk

Source: `ch-markov.tex:mesloisinv`, lines 1680–1688, cited by `inv-irr`.
The explicit source specialization p=2/3 has invariant weights 1 and 2^x.
Both are positive and finite at every integer, and are not proportional.
Positive nearest-neighbor paths prove irreducibility. If a state were
recurrent, the proved source representation would force these invariant
weights proportional, so the actual chain is transient. This witnesses
more than one invariant ray in the transient branch; no recurrence or
classification premise is supplied.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

def biasedIntegerKernel (x y : ℤ) : ℝ≥0∞ :=
  (if y = x + 1 then ((2 / 3 : NNReal) : ℝ≥0∞) else 0) +
    (if y = x - 1 then ((1 / 3 : NNReal) : ℝ≥0∞) else 0)

def integerExponentialWeight (x : ℤ) : ℝ≥0∞ := ((2 : NNReal) ^ x : NNReal)

theorem biasedIntegerKernel_row_sum : ∀ x, ∑' y, biasedIntegerKernel x y = 1 := by
  intro x
  unfold biasedIntegerKernel
  rw [ENNReal.tsum_add]
  simp only [tsum_ite_eq]
  norm_cast
  norm_num

/-- Explicit balance equation from the source two incoming arrows. -/
theorem biasedIntegerKernel_action (μ : ℤ → ℝ≥0∞) (y : ℤ) :
    (∑' x, biasedIntegerKernel x y * μ x) =
      ((2 / 3 : NNReal) : ℝ≥0∞) * μ (y - 1) +
        ((1 / 3 : NNReal) : ℝ≥0∞) * μ (y + 1) := by
  unfold biasedIntegerKernel
  simp_rw [add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add]
  have hplus (x : ℤ) : y = x + 1 ↔ x = y - 1 := by omega
  have hminus (x : ℤ) : y = x - 1 ↔ x = y + 1 := by omega
  simp_rw [hplus, hminus]
  simp only [tsum_ite_eq]

theorem biasedIntegerKernel_counting_invariant :
    InvariantENNWeight biasedIntegerKernel (fun _ => 1) := by
  intro y
  rw [biasedIntegerKernel_action]
  simp only [mul_one]
  norm_cast
  norm_num

theorem biasedIntegerKernel_exponential_invariant :
    InvariantENNWeight biasedIntegerKernel integerExponentialWeight := by
  intro y
  rw [biasedIntegerKernel_action]
  unfold integerExponentialWeight
  norm_cast
  rw [zpow_sub₀ (by norm_num : (2 : NNReal) ≠ 0),
    zpow_add₀ (by norm_num : (2 : NNReal) ≠ 0)]
  norm_num
  field_simp
  ring

theorem integerExponentialWeight_pos_finite (x : ℤ) :
    0 < integerExponentialWeight x ∧ integerExponentialWeight x ≠ ⊤ := by
  exact ⟨ENNReal.coe_pos.mpr (zpow_pos (by norm_num) x), ENNReal.coe_ne_top⟩

/-- The two source invariant weights are not multiples, seen at 0 and 1. -/
theorem integerExponentialWeight_not_proportional_to_counting :
    ¬ ∃ c : ℝ≥0∞, ∀ x : ℤ, integerExponentialWeight x = c * 1 := by
  rintro ⟨c, hc⟩
  have hzero := hc 0
  have hone := hc 1
  have hcOne : c = 1 := by simpa [integerExponentialWeight] using hzero.symm
  norm_num [integerExponentialWeight, hcOne] at hone

theorem biasedIntegerKernel_irreducible :
    ∀ x y : ℤ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower biasedIntegerKernel n x y := by
  apply integerNearestNeighbor_irreducible
  · intro x
    have hne : x + 1 ≠ x - 1 := by omega
    simp [biasedIntegerKernel, hne]
  · intro x
    have hne : x - 1 ≠ x + 1 := by omega
    simp [biasedIntegerKernel, hne]

/-- Recurrence would force the two concrete source measures proportional;
hence the actual biased source chain is transient. -/
theorem biasedIntegerKernel_transient :
    CanonicalKernelTransient biasedIntegerKernel biasedIntegerKernel_row_sum := by
  intro x
  by_contra hnot
  have hrho : canonicalReturnProbability biasedIntegerKernel biasedIntegerKernel_row_sum x x = 1 :=
    le_antisymm (canonicalReturnProbability_le_one _ _ x x) (le_of_not_gt hnot)
  have hrec := (canonical_recurrentAt_iff_returnProbability_eq_one _ _ x).mpr hrho
  have hRone (y : ℤ) : canonicalReturnOccupationWeight biasedIntegerKernel
      biasedIntegerKernel_row_sum x y = 1 := by
    have h := invariantWeight_eq_scaled_canonicalReturnOccupation biasedIntegerKernel
      biasedIntegerKernel_row_sum (fun _ => 1) biasedIntegerKernel_counting_invariant
      (fun _ => by norm_num) ⟨0, by norm_num⟩ biasedIntegerKernel_irreducible x hrec y
    simpa using h.symm
  apply integerExponentialWeight_not_proportional_to_counting
  refine ⟨integerExponentialWeight x, ?_⟩
  intro y
  have h := invariantWeight_eq_scaled_canonicalReturnOccupation biasedIntegerKernel
    biasedIntegerKernel_row_sum integerExponentialWeight biasedIntegerKernel_exponential_invariant
    (fun z => (integerExponentialWeight_pos_finite z).2)
    ⟨0, (integerExponentialWeight_pos_finite 0).1⟩ biasedIntegerKernel_irreducible x hrec y
  simpa only [hRone y] using h

/-- Explicit transient irreducible kernel with two nonproportional source
invariant measures, witnessing the `>1` alternative in `inv-irr`. -/
theorem transient_invariantCone_more_than_one_ray :
    CanonicalKernelTransient biasedIntegerKernel biasedIntegerKernel_row_sum ∧
      (∀ x y : ℤ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower biasedIntegerKernel n x y) ∧
      InvariantENNWeight biasedIntegerKernel (fun _ => 1) ∧
      InvariantENNWeight biasedIntegerKernel integerExponentialWeight ∧
      (∀ x : ℤ, 0 < integerExponentialWeight x ∧ integerExponentialWeight x ≠ ⊤) ∧
      (¬ ∃ c : ℝ≥0∞, ∀ x : ℤ, integerExponentialWeight x = c * 1) := by
  exact ⟨biasedIntegerKernel_transient, biasedIntegerKernel_irreducible,
    biasedIntegerKernel_counting_invariant, biasedIntegerKernel_exponential_invariant,
    integerExponentialWeight_pos_finite, integerExponentialWeight_not_proportional_to_counting⟩

/-- The exponential source mass agrees with its finite real-valued form. -/
theorem integerExponentialWeight_toReal (x : ℤ) :
    (integerExponentialWeight x).toReal = (2 : ℝ) ^ x := by
  change (((2 : NNReal) ^ x : NNReal) : ℝ) = (2 : ℝ) ^ x
  rw [NNReal.coe_zpow]
  rfl

/-- The real-valued forms of the two concrete source invariant weights. -/
def biasedIntegerInvariantRealPair : Fin 2 → (ℤ → ℝ) :=
  ![fun _ => 1, fun x => (2 : ℝ) ^ x]

/-- The invariant cone has at least two real independent directions, so the
`>1` assertion is also expressed as genuine real linear independence. -/
theorem biasedIntegerInvariantRealPair_linearIndependent :
    LinearIndependent ℝ biasedIntegerInvariantRealPair := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero := congrFun hc 0
  have hone := congrFun hc 1
  simp [biasedIntegerInvariantRealPair, Fin.sum_univ_two] at hzero hone
  fin_cases i
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith

end ProSto.Markov
