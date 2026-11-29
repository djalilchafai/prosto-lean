import ProSto.Markov.IrreducibleRecurrenceClassification

/-!
# Finite-state positive recurrence and an infinite-state witness

Sources: `ch-markov.tex:inv-irr-pos`, finite/infinite-state clause, and the
full-support iid example `mesloisinv` at 1658–1662 and `iid` at 1010–1034.
Finite irreducible kernels have finite actual mean return (finite singleton
occupation sums), hence recurrence and an invariant law. The source's iid
construction supplies an explicit infinite-state positive recurrent example:
a geometric law on ℕ, repeated independently at every time.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Finite-state irreducibility forces positive recurrence without assuming
recurrence or an invariant law. The unique law is constructed by occupation
normalization, as in the source. -/
theorem finite_irreducible_positiveRecurrent [Finite E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) (x₀ : E) :
    CanonicalKernelRecurrent K hK ∧ (∀ x, canonicalMeanReturnTime K hK x < ⊤) ∧
      (∃! π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1) := by
  have hmean := canonicalMeanReturnTime_lt_top_of_finite K hK hirr
  have hrec : CanonicalKernelRecurrent K hK := fun x =>
    canonical_recurrentAt_of_meanReturnTime_lt_top K hK x (hmean x)
  exact ⟨hrec, hmean,
    (existsUnique_invariantProbability_iff_meanReturnTime_lt_top K hK hirr x₀ (hrec x₀)).mpr
      (hmean x₀)⟩

/-- The source iid kernel: every transition row is the same probability. -/
def iidProbabilityKernel (π : E → ℝ≥0∞) : E → E → ℝ≥0∞ := fun _ y => π y

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- All rows of the iid kernel are stochastic. -/
theorem iidProbabilityKernel_row_sum (π : E → ℝ≥0∞) (hπ : ∑' y, π y = 1) :
    ∀ x, ∑' y, iidProbabilityKernel π x y = 1 := fun _ => hπ

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
/-- The common iid probability is invariant, as stated in `mesloisinv`. -/
theorem iidProbabilityKernel_invariant (π : E → ℝ≥0∞) (hπ : ∑' y, π y = 1) :
    InvariantENNWeight (iidProbabilityKernel π) π := by
  intro y
  change (∑' z, π y * π z) = π y
  rw [ENNReal.tsum_mul_left, hπ, mul_one]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A strictly positive common iid law makes the kernel irreducible in one
step, using the source positive-length convention. -/
theorem iidProbabilityKernel_irreducible (π : E → ℝ≥0∞) (hpos : ∀ y, 0 < π y) :
    ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower (iidProbabilityKernel π) n x y := by
  intro x y
  refine ⟨1, by omega, ?_⟩
  simpa [countableKernelPower, countableKernelComp, iidProbabilityKernel, ite_mul] using hpos y

/-- A concrete full-support law on the infinite state space ℕ. -/
def geometricIidMass (n : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (n + 1)

theorem geometricIidMass_sum : ∑' n, geometricIidMass n = 1 := by
  unfold geometricIidMass
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem geometricIidMass_pos (n : ℕ) : 0 < geometricIidMass n := by
  unfold geometricIidMass
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

/-- Explicit infinite-state positive recurrent iid kernel. It has the
geometric invariant probability, finite actual mean return at every state,
and the source reciprocal mean-return formula. -/
theorem geometricIid_infinite_positiveRecurrent :
    let K := iidProbabilityKernel geometricIidMass
    let hK := iidProbabilityKernel_row_sum geometricIidMass geometricIidMass_sum
    Infinite ℕ ∧ CanonicalKernelRecurrent K hK ∧
      (∀ x : ℕ, canonicalMeanReturnTime K hK x < ⊤ ∧
        geometricIidMass x = (canonicalMeanReturnTime K hK x)⁻¹) ∧
      (∃! π : ℕ → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1) := by
  let K := iidProbabilityKernel geometricIidMass
  let hK := iidProbabilityKernel_row_sum geometricIidMass geometricIidMass_sum
  have hirr := iidProbabilityKernel_irreducible geometricIidMass geometricIidMass_pos
  have hprob := irreducible_invariantProbability_positiveRecurrent K hK geometricIidMass
    (iidProbabilityKernel_invariant geometricIidMass geometricIidMass_sum) geometricIidMass_sum hirr
  refine ⟨inferInstance, hprob.1, hprob.2, ?_⟩
  exact (existsUnique_invariantProbability_iff_meanReturnTime_lt_top K hK hirr 0 (hprob.1 0)).mpr
    (hprob.2 0).1

end ProSto.Markov
