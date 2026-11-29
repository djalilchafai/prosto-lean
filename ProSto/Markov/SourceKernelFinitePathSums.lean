import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.PeriodReturnKernelClosure

/-!
# Finite path sums and both transition-power recurrences

Source: `ch-markov.tex:304–323`, following `line-191`. The actual law started
at x is partitioned into complete finite paths with fixed endpoints. Prefix
products give the finite-path sum, then the right and left product formulas
and stochastic rows identify the source conditional transition kernels.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Complete finite paths with the source prescribed endpoints. -/
def sourceKernelEndpointPaths (n : ℕ) (x y : E) :=
  {a : Fin (n + 1) → E // a 0 = x ∧ a (Fin.last n) = y}

omit [Countable E] [DecidableEq E] in
private theorem sourcePathSum_history_measurable (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet (pathHistoryCylinder n a) := by
  have hset : pathHistoryCylinder n a =
      ⋂ i : Fin (n + 1), {ω : ℕ → E | ω i.val = a i} := by
    ext ω
    simp [pathHistoryCylinder]
  rw [hset]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_singleton (a i)).preimage (measurable_pi_apply i.val))

/-- The original finite path sum for Pⁿ(x,y), with an empty-interior path
when n=1 and the correct diagonal identity when n=0. -/
theorem sourceKernelPower_eq_endpoint_path_sum
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (n : ℕ) (x y : E) :
    countableKernelPower K n x y =
      ∑' a : sourceKernelEndpointPaths n x y, ∏ i : Fin n,
        K (a.val ⟨i.val, by omega⟩) (a.val ⟨i.val + 1, by omega⟩) := by
  let L := canonicalSourceLawFrom K hK x
  let : Countable (sourceKernelEndpointPaths n x y) := Subtype.val_injective.countable
  have hmass : L.measure {ω | ω 0 = x ∧ ω n = y} = countableKernelPower K n x y := by
    have h := canonicalSourceLaw_initial_final_joint L.initialLaw L.initialLaw_sum K hK x n x y
    change L.measure {ω | ω 0 = x ∧ ω n = y} = L.initialLaw x * countableKernelPower K n x y at h
    have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hK x
    simpa only [hx, one_mul] using h
  let cylinders : sourceKernelEndpointPaths n x y → Set (ℕ → E) :=
    fun a => pathHistoryCylinder n a.val
  have hset : {ω : ℕ → E | ω 0 = x ∧ ω n = y} = ⋃ a, cylinders a := by
    ext ω
    constructor
    · rintro ⟨hx, hy⟩
      refine Set.mem_iUnion.mpr ⟨⟨(fun i => ω i.val), hx, hy⟩, ?_⟩
      intro i
      rfl
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      exact ⟨(ha 0).trans a.property.1, (ha (Fin.last n)).trans a.property.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint cylinders) := by
    intro a b hab
    change Disjoint (cylinders a) (cylinders b)
    rw [Set.disjoint_left]
    intro ω ha hb
    apply hab
    apply Subtype.ext
    funext i
    exact (ha i).symm.trans (hb i)
  have hmeas (a : sourceKernelEndpointPaths n x y) : MeasurableSet (cylinders a) :=
    sourcePathSum_history_measurable n a.val
  rw [← hmass, hset, measure_iUnion hdisj hmeas]
  apply tsum_congr
  intro a
  rw [sourceMarkovPathLaw_historyCylinder_eq_weight L n a.val]
  simp [L, canonicalSourceLawFrom, canonicalSourceLaw, constructCmEFinitePathWeight, a.property.1]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The source right recurrence Pⁿ⁺¹=PⁿP. -/
theorem sourceKernelPower_right_recurrence (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) :
    countableKernelPower K (n + 1) x y = ∑' z, countableKernelPower K n x z * K z y := rfl

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The source left recurrence Pⁿ⁺¹=PPⁿ, from the power semigroup identity. -/
theorem sourceKernelPower_left_recurrence (K : E → E → ℝ≥0∞) (n : ℕ) (x y : E) :
    countableKernelPower K (n + 1) x y = ∑' z, K x z * countableKernelPower K n z y := by
  rw [show n + 1 = 1 + n by omega, countableKernelPower_add]
  have hone (z : E) : countableKernelPower K 1 x z = K x z := by
    simp [countableKernelPower, countableKernelComp, ite_mul]
  simp_rw [hone]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- All source iterated kernels have stochastic rows. -/
theorem sourceKernelPower_row_sum
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (n : ℕ) (x : E) :
    (∑' y, countableKernelPower K n x y) = 1 := by
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change (∑' y, ∑' z, countableKernelPower K n x z * K z y) = 1
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hK, mul_one]
    exact ih

end ProSto.Markov
