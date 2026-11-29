import ProSto.Markov.KolmogorovSourceCocycle
import ProSto.Markov.ReversibleWeightAlgebra

/-! Stochastic source rows give finite edge probabilities and actual
positive paths from positive matrix powers. These are derived interfaces for
the source cocycle construction, not additional assumptions at its endpoint. -/
open Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E]

def sourceCycleRealKernel (K : E → E → ℝ≥0∞) (x y : E) : ℝ := (K x y).toReal

omit [DecidableEq E] in
theorem sourceCycleKernel_entry_finite (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (x y : E) : K x y ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  calc
    K x y ≤ ∑' z, K x z := ENNReal.le_tsum y
    _ = 1 := hrow x

omit [DecidableEq E] in
theorem sourceCycleRealKernel_positive_iff (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (x y : E) :
    0 < sourceCycleRealKernel K x y ↔ 0 < K x y := by
  constructor
  · intro h
    apply pos_iff_ne_zero.mpr
    intro hz
    rw [sourceCycleRealKernel, hz, ENNReal.toReal_zero] at h
    exact (lt_irrefl 0) h
  · intro h
    exact ENNReal.toReal_pos h.ne' (sourceCycleKernel_entry_finite K hrow x y)

theorem sourceCyclePath_of_power_positive (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) :
    ∀ (n : ℕ) (x y : E), 0 < countableKernelPower K n x y →
      Nonempty (SourceCyclePath (sourceCycleRealKernel K) x y) := by
  intro n
  induction n with
  | zero =>
    intro x y h
    have he : x=y := by
      by_contra hn
      simp [countableKernelPower, hn] at h
    subst y
    exact ⟨.nil x⟩
  | succ n ih =>
    intro x y h
    have he : ∃ z, 0 < countableKernelPower K n x z * K z y := by
      by_contra! hz
      have ht : countableKernelPower K (n+1) x y = 0 := by
        change (∑' z, countableKernelPower K n x z * K z y) = 0
        apply ENNReal.tsum_eq_zero.mpr
        intro z
        exact le_antisymm (hz z) bot_le
      rw [ht] at h
      exact (lt_irrefl 0) h
    obtain ⟨z, hz⟩ := he
    have hp : 0 < countableKernelPower K n x z := by
      apply pos_iff_ne_zero.mpr
      intro hh
      rw [hh, zero_mul] at hz
      exact (lt_irrefl 0) hz
    have hk : 0 < K z y := by
      apply pos_iff_ne_zero.mpr
      intro hh
      rw [hh, mul_zero] at hz
      exact (lt_irrefl 0) hz
    obtain ⟨p⟩ := ih x z hp
    exact ⟨p.append (.cons ((sourceCycleRealKernel_positive_iff K hrow z y).mpr hk) (.nil y))⟩

/-- The source's literal cycle product equality, including its harmless
zero-edge-length tautology so all finite paths share one indexing type. -/
def SourceKernelCycleIdentity (K : E → E → ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∀ a : Fin (n+1) → E, a (Fin.last n) = a 0 →
    (∏ i : Fin n, K (a i.castSucc) (a i.succ)) =
      ∏ i : Fin n, K (a i.succ) (a i.castSucc)

omit [DecidableEq E] in
/-- Equivalent to the printed indexing with n+1 edges; the only additional
zero-length case is the empty-product identity 1=1. -/
theorem sourceKernelCycles_iff_printed (K : E → E → ℝ≥0∞) :
    SourceKernelCycleIdentity K ↔
      ∀ n : ℕ, ∀ a : Fin (n+2) → E, a (Fin.last (n+1)) = a 0 →
        (∏ i : Fin (n+1), K (a i.castSucc) (a i.succ)) =
          ∏ i : Fin (n+1), K (a i.succ) (a i.castSucc) := by
  constructor
  · intro hc n
    exact hc (n+1)
  · intro hc n
    cases n with
    | zero => intro a ha; simp
    | succ n => exact hc n

omit [DecidableEq E] in
theorem sourcePositiveCycleIdentity_of_kernelCycles (K : E → E → ℝ≥0∞)
    (hc : SourceKernelCycleIdentity K) : SourcePositiveCycleIdentity (sourceCycleRealKernel K) := by
  intro x p
  have hh := congrArg ENNReal.toReal (hc p.length p.vertices (by
    rw [p.vertices_last, p.vertices_first]))
  rw [p.forward_eq_vertex_product, p.backward_eq_vertex_product]
  simpa only [ENNReal.toReal_prod, sourceCycleRealKernel] using hh

omit [DecidableEq E] in
theorem sourceCycleRealKernel_symmetricSupport (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (hsym : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    ∀ x y, 0 < sourceCycleRealKernel K x y ↔ 0 < sourceCycleRealKernel K y x := by
  intro x y
  rw [sourceCycleRealKernel_positive_iff K hrow x y,
    sourceCycleRealKernel_positive_iff K hrow y x]
  exact hsym x y

end ProSto.Markov
