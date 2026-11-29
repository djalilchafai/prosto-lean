import ProSto.Markov.ReversibleFinitePathWeights
import ProSto.Markov.InvariantWeightAlgebra

/-!
# Algebraic clauses of the source reversible-measure theorem

Source: `ch-markov.tex:2945–2975`, items (ii)–(v). In particular the converse
of reversible-implies-invariant is refuted by a concrete directed three-cycle.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

theorem sourceDetailedBalance_scale
    (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (h : SourceDetailedBalance μ K) (c : ℝ≥0∞) :
    SourceDetailedBalance (fun x => c * μ x) K := by
  intro x y
  simpa only [mul_assoc] using congrArg (fun z => c * z) (h x y)

/-- Normalize the actual finite, nonzero total mass, preserving reversibility. -/
theorem sourceDetailedBalance_normalized_probability
    (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (h : SourceDetailedBalance μ K)
    (hzero : (∑' x, μ x) ≠ 0) (hfinite : (∑' x, μ x) ≠ ⊤) :
    (∑' x, (∑' z, μ z)⁻¹ * μ x) = 1 ∧
      SourceDetailedBalance (fun x => (∑' z, μ z)⁻¹ * μ x) K := by
  constructor
  · rw [ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel hzero hfinite]
  · exact sourceDetailedBalance_scale μ K h _

theorem source_counting_invariant_iff_transpose_stochastic
    (K : E → E → ℝ≥0∞) :
    InvariantENNWeight K (fun _ => 1) ↔ ∀ y, ∑' x, K x y = 1 := by
  simp [InvariantENNWeight]

theorem source_counting_reversible_iff_symmetric
    (K : E → E → ℝ≥0∞) :
    SourceDetailedBalance (fun _ => 1) K ↔ ∀ x y, K x y = K y x := by
  simp [SourceDetailedBalance]

theorem source_reversible_implies_invariant
    (μ : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (h : SourceDetailedBalance μ K) :
    InvariantENNWeight K μ := by
  intro y
  calc
    (∑' x, K x y * μ x) = ∑' x, μ y * K y x := by
      apply tsum_congr
      intro x
      rw [mul_comm, h x y]
    _ = μ y := by rw [ENNReal.tsum_mul_left, hK, mul_one]

/-- A deterministic clockwise transition on three states. -/
def sourceThreeCycleKernel (x y : Fin 3) : ℝ≥0∞ :=
  if y.val = (x.val + 1) % 3 then 1 else 0

/-- The invariant counting measure on a directed three-cycle is not reversible. -/
theorem source_invariant_not_reversible_counterexample :
    (∀ x, ∑' y, sourceThreeCycleKernel x y = 1) ∧
    InvariantENNWeight sourceThreeCycleKernel (fun _ => 1) ∧
    ¬ SourceDetailedBalance (fun _ => 1) sourceThreeCycleKernel := by
  constructor
  · intro x
    fin_cases x <;> simp only [tsum_fintype, Fin.sum_univ_succ] <;>
      norm_num [sourceThreeCycleKernel]
  constructor
  · intro y
    fin_cases y <;> simp only [tsum_fintype, Fin.sum_univ_succ] <;>
      norm_num [sourceThreeCycleKernel]
  · intro h
    have h01 := h (0 : Fin 3) (1 : Fin 3)
    norm_num [sourceThreeCycleKernel] at h01

end ProSto.Markov
