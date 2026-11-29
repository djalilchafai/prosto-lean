import ProSto.Markov.MeanVisitsCanonicalSourceLaw
import ProSto.Markov.ConstructCmSelectedPrefixSuffixCylinder

/-!
# Kernel-power marginals of the actual constructed chain

Source: `ch-markov.tex`, cylinder law and iterates, used by `inv-irr` in the
transient dominated-convergence proof. The deterministic-time one-step joint
identity is derived from selected-prefix suffix cylinders, and the ordinary
forward recursion is obtained by partitioning by the previous state.
No marginal or weak/strong Markov identity is an input.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Changing the sampler fallback state does not change the constructed path
law. This follows from the proved source conditional-law characterization. -/
theorem canonicalSourceLaw_measure_default_independent
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (a b : E) :
    (canonicalSourceLaw ν hν K hK a).measure =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK b := by
  exact sourceMarkovPathLaw_eq_constructCm (canonicalSourceLaw ν hν K hK a) b

/-- The actual deterministic-time joint transition factorization. -/
theorem canonicalSourceLaw_joint_next
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default : E)
    (n : ℕ) (z y : E) :
    (canonicalSourceLaw ν hν K hK default).measure {ω | ω n = z ∧ ω (n + 1) = y} =
      (canonicalSourceLaw ν hν K hK default).measure {ω | ω n = z} * K z y := by
  let b : Fin 2 → E := ![z, y]
  let c : Fin 1 → E := fun _ => z
  have hzero := constructCmPathLaw_selectedPrefix_suffix_cylinder ν hν K hK default
    n 0 Set.univ MeasurableSet.univ c
  have hone := constructCmPathLaw_selectedPrefix_suffix_cylinder ν hν K hK default
    n 1 Set.univ MeasurableSet.univ b
  have hsetzero : constructCmSelectedPrefixSuffixEvent n 0 Set.univ c =
      {ω : ℕ → E | ω n = z} := by
    ext ω
    change (True ∧ (fun j : Fin 1 => ω (n + j.val)) = c) ↔ ω n = z
    simp only [true_and, funext_iff]
    constructor
    · intro h
      simpa [c] using h 0
    · intro h j
      have hj : j.val = 0 := by omega
      simpa [c, hj] using h
  have hsetone : constructCmSelectedPrefixSuffixEvent n 1 Set.univ b =
      {ω : ℕ → E | ω n = z ∧ ω (n + 1) = y} := by
    ext ω
    change (True ∧ (fun j : Fin 2 => ω (n + j.val)) = b) ↔ _
    simp only [true_and, funext_iff]
    constructor
    · intro h
      exact ⟨by simpa [b] using h 0, by simpa [b] using h 1⟩
    · rintro ⟨hz, hy⟩ j
      fin_cases j
      · simpa [b] using hz
      · simpa [b] using hy
  rw [hsetzero] at hzero
  rw [hsetone] at hone
  simp only [Fin.prod_univ_zero, mul_one] at hzero
  simp [b, c] at hone hzero
  rw [← hzero] at hone
  exact hone

/-- Countable partition by `Xₙ` gives the actual forward marginal recursion. -/
theorem canonicalSourceLaw_marginal_succ
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default : E)
    (n : ℕ) (y : E) :
    (canonicalSourceLaw ν hν K hK default).measure {ω | ω (n + 1) = y} =
      ∑' z, (canonicalSourceLaw ν hν K hK default).measure {ω | ω n = z} * K z y := by
  let S : E → Set (ℕ → E) := fun z => {ω | ω n = z ∧ ω (n + 1) = y}
  have hset : {ω : ℕ → E | ω (n + 1) = y} = ⋃ z, S z := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨ω n, rfl, h⟩, fun ⟨z, hz, hy⟩ => hy⟩
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro z w hzw
    change Disjoint (S z) (S w)
    rw [Set.disjoint_left]
    exact fun ω hz hw => hzw (hz.1.symm.trans hw.1)
  have hmeas (z : E) : MeasurableSet (S z) :=
    ((measurableSet_singleton z).preimage (measurable_pi_apply n)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1)))
  rw [hset, measure_iUnion hdisj hmeas]
  exact tsum_congr (fun z => canonicalSourceLaw_joint_next ν hν K hK default n z y)

/-- One-time marginal probabilities of the genuine constructed chain are
exactly the iterated stochastic kernel entries. -/
theorem canonicalSourceLawFrom_marginal [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) (n : ℕ) (y : E) :
    (canonicalSourceLawFrom K hK x).measure {ω | ω n = y} =
      countableKernelPower K n x y := by
  induction n generalizing y with
  | zero =>
    rw [(canonicalSourceLawFrom K hK x).initial_atom y]
    by_cases hxy : x = y
    · subst y
      simp [canonicalSourceLawFrom_initial_self, countableKernelPower]
    · have hyx : y ≠ x := Ne.symm hxy
      simp [canonicalSourceLawFrom, canonicalSourceLaw, countableKernelPower, hxy, hyx]
  | succ n ih =>
    have hstep := canonicalSourceLaw_marginal_succ
      (canonicalSourceLawFrom K hK x).initialLaw (canonicalSourceLawFrom K hK x).initialLaw_sum
      K hK x n y
    change (canonicalSourceLawFrom K hK x).measure {ω | ω (n + 1) = y} = _ at hstep
    rw [hstep]
    change (∑' z, (canonicalSourceLawFrom K hK x).measure {ω | ω n = z} * K z y) = _
    simp_rw [ih]
    rfl

end ProSto.Markov
