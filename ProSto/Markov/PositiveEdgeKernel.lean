import ProSto.Markov.LgnMarkovFullSourceTheorem
import ProSto.Markov.NaturalPositivePaths

/-! Source `estimP`: the printed edge state space and its transition kernel.
Rows, invariant mass and positive irreducibility are derived from the original
stochastic matrix; no edge-chain contract is a premise. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

abbrev PositiveEdge (K : E → E → ℝ≥0∞) := {p : E×E // 0 < K p.1 p.2}

def positiveEdgeKernel (K : E → E → ℝ≥0∞) (a b : PositiveEdge K) : ℝ≥0∞ :=
  if a.val.2 = b.val.1 then K b.val.1 b.val.2 else 0

theorem positiveEdge_tsum_eq_full (K : E → E → ℝ≥0∞) (f : E×E → ℝ≥0∞)
    (hf : ∀ p, K p.1 p.2 = 0 → f p = 0) :
    (∑' a : PositiveEdge K, f a.val) = ∑' p : E×E, f p := by
  refine tsum_subtype_eq_of_support_subset (s := {p : E × E | 0 < K p.1 p.2}) ?_
  intro p hp
  by_contra hn
  have hz : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hn) bot_le
  exact hp (hf p hz)

theorem positiveEdgeKernel_row_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (a : PositiveEdge K) :
    ∑' b : PositiveEdge K, positiveEdgeKernel K a b = 1 := by
  unfold positiveEdgeKernel
  rw [positiveEdge_tsum_eq_full K (fun p : E×E => if a.val.2 = p.1 then K p.1 p.2 else 0) (by intro p hp; simp [hp])]
  rw [tsum_prod', tsum_eq_single a.val.2]
  · simp [hK]
  · intro z hz
    simp [Ne.symm hz]

def positiveEdgeWeight (K : E → E → ℝ≥0∞) (π : E → ℝ≥0∞) (a : PositiveEdge K) : ℝ≥0∞ :=
  π a.val.1 * K a.val.1 a.val.2

theorem positiveEdgeWeight_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (π : E → ℝ≥0∞) (hπ : ∑' x, π x = 1) :
    ∑' a : PositiveEdge K, positiveEdgeWeight K π a = 1 := by
  unfold positiveEdgeWeight
  rw [positiveEdge_tsum_eq_full K (fun p : E×E => π p.1 * K p.1 p.2) (by intro p hp; simp [hp]), tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, hK, mul_one]
  exact hπ

/-- The original invariant edge law is the actual weight π(x)K(x,y). -/
theorem positiveEdgeWeight_invariant (K : E → E → ℝ≥0∞)
    (π : E → ℝ≥0∞) (hπ : InvariantENNWeight K π) :
    InvariantENNWeight (positiveEdgeKernel K) (positiveEdgeWeight K π) := by
  intro b
  unfold positiveEdgeKernel positiveEdgeWeight
  rw [positiveEdge_tsum_eq_full K (fun p : E×E => (if p.2 = b.val.1 then K b.val.1 b.val.2 else 0) * (π p.1 * K p.1 p.2)) (by intro p hp; simp [hp]), tsum_prod']
  have he (x : E) : (∑' y, (if y=b.val.1 then K b.val.1 b.val.2 else 0) * (π x * K x y)) =
      (K x b.val.1 * π x) * K b.val.1 b.val.2 := by
    rw [tsum_eq_single b.val.1]
    · simp; ring
    · intro y hy; simp [hy]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right, hπ b.val.1]

/-- Literal powers of the printed edge kernel, including all zero edges by
support extension. One edge step advances the original intermediate state. -/
theorem positiveEdgeKernel_power (K : E → E → ℝ≥0∞) (n : ℕ)
    (a b : PositiveEdge K) :
    countableKernelPower (positiveEdgeKernel K) (n+1) a b =
      countableKernelPower K n a.val.2 b.val.1 * K b.val.1 b.val.2 := by
  induction n generalizing b with
  | zero =>
    rw [countableKernelPower_one]
    simp [countableKernelPower, positiveEdgeKernel, ite_mul]
  | succ n ih =>
    change (∑' c : PositiveEdge K, countableKernelPower (positiveEdgeKernel K) (n+1) a c *
      positiveEdgeKernel K c b) = _
    simp_rw [ih]
    unfold positiveEdgeKernel
    rw [positiveEdge_tsum_eq_full K (fun p : E×E => (countableKernelPower K n a.val.2 p.1 * K p.1 p.2) * (if p.2 = b.val.1 then K b.val.1 b.val.2 else 0)) (by intro p hp; simp [hp]), tsum_prod']
    have he (x : E) : (∑' y, (countableKernelPower K n a.val.2 x * K x y) *
        (if y=b.val.1 then K b.val.1 b.val.2 else 0)) =
        (countableKernelPower K n a.val.2 x * K x b.val.1) * K b.val.1 b.val.2 := by
      rw [tsum_eq_single b.val.1]
      · simp
      · intro y hy; simp [hy]
    simp_rw [he]
    rw [ENNReal.tsum_mul_right]
    rfl

theorem positiveEdgeKernel_irreducible (K : E → E → ℝ≥0∞)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v) :
    ∀ a b : PositiveEdge K, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower (positiveEdgeKernel K) n a b := by
  intro a b
  obtain ⟨n, hn, hp⟩ := hirr a.val.2 b.val.1
  refine ⟨n+1, by omega, ?_⟩
  rw [positiveEdgeKernel_power]
  exact ENNReal.mul_pos hp.ne' b.property.ne'

/-- The derived invariant probability and irreducibility force actual edge
recurrence and finite actual mean returns, as in the printed proof. -/
theorem positiveEdgeKernel_positiveRecurrent (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (π : E → ℝ≥0∞) (hπ : InvariantENNWeight K π) (hπsum : ∑' x, π x = 1) :
    CanonicalKernelRecurrent (positiveEdgeKernel K) (positiveEdgeKernel_row_sum K hK) ∧
    ∀ a : PositiveEdge K, canonicalMeanReturnTime (positiveEdgeKernel K) (positiveEdgeKernel_row_sum K hK) a < ⊤ := by
  have hh := irreducible_invariantProbability_positiveRecurrent (positiveEdgeKernel K)
    (positiveEdgeKernel_row_sum K hK) (positiveEdgeWeight K π)
    (positiveEdgeWeight_invariant K π hπ) (positiveEdgeWeight_sum K hK π hπsum)
    (positiveEdgeKernel_irreducible K hirr)
  exact ⟨hh.1, fun a => (hh.2 a).1⟩

end ProSto.Markov
