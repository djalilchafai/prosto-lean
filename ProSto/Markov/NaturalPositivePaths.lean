import ProSto.Markov.KernelPowerGreenCommunication

/-!
# Positive paths on ℕ for the source invariant-cone examples

Sources: Derman `mesloisinv` and the supplemental reflected birth-death
witness. Paths are built from positive upward transitions and either positive
resets or positive nearest-neighbor downward transitions. Endpoints equal at
zero use the explicit two-step loop, preserving the course n≥1 convention.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem countableKernelPower_one {E : Type*} [DecidableEq E]
    (K : E → E → ℝ≥0∞) (x y : E) : countableKernelPower K 1 x y = K x y := by
  simp [countableKernelPower, countableKernelComp, ite_mul]

theorem countableKernelPower_pos_concat {E : Type*} [DecidableEq E]
    (K : E → E → ℝ≥0∞) (n m : ℕ) (x z y : E)
    (hleft : 0 < countableKernelPower K n x z)
    (hright : 0 < countableKernelPower K m z y) :
    0 < countableKernelPower K (n + m) x y := by
  rw [greenCountableKernelPower_add]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt hleft) (ne_of_gt hright))
    (ENNReal.le_tsum (f := fun w => countableKernelPower K n x w * countableKernelPower K m w y) z)

private theorem natural_power_up (K : ℕ → ℕ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1)) (n : ℕ) : 0 < countableKernelPower K n 0 n := by
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    have hstep : 0 < countableKernelPower K 1 n (n + 1) := by
      simpa only [countableKernelPower_one] using hup n
    exact countableKernelPower_pos_concat K n 1 0 n (n + 1) ih hstep

private theorem natural_irreducible_of_positive_zero_paths (K : ℕ → ℕ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1))
    (hzero : ∀ x, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x 0) :
    ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y := by
  intro x y
  obtain ⟨n, hn, hx⟩ := hzero x
  exact ⟨n + y, by omega,
    countableKernelPower_pos_concat K n y x 0 y hx (natural_power_up K hup y)⟩

/-- Irreducibility of upward/reset kernels such as the source Derman chain. -/
theorem naturalResetUpward_irreducible (K : ℕ → ℕ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1)) (hreset : ∀ x, 0 < x → 0 < K x 0) :
    ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y := by
  apply natural_irreducible_of_positive_zero_paths K hup
  intro x
  cases x with
  | zero =>
    refine ⟨2, by omega, ?_⟩
    apply countableKernelPower_pos_concat K 1 1 0 1 0
    · simpa only [countableKernelPower_one] using hup 0
    · simpa only [countableKernelPower_one] using hreset 1 (by omega)
  | succ x => exact ⟨1, by omega, by simpa only [countableKernelPower_one] using hreset (x + 1) (by omega)⟩

/-- Irreducibility of reflected nearest-neighbor kernels with both directions
positive, including the supplementary transient cone-one example. -/
theorem naturalNearestNeighbor_irreducible (K : ℕ → ℕ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1)) (hdown : ∀ x, 0 < K (x + 1) x) :
    ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y := by
  have hdownPath : ∀ x, 0 < countableKernelPower K x x 0 := by
    intro x
    induction x with
    | zero => simp [countableKernelPower]
    | succ x ih =>
      have hstep : 0 < countableKernelPower K 1 (x + 1) x := by
        simpa only [countableKernelPower_one] using hdown x
      simpa only [Nat.add_comm 1 x] using countableKernelPower_pos_concat K 1 x (x + 1) x 0 hstep ih
  apply natural_irreducible_of_positive_zero_paths K hup
  intro x
  cases x with
  | zero =>
    refine ⟨2, by omega, ?_⟩
    apply countableKernelPower_pos_concat K 1 1 0 1 0
    · simpa only [countableKernelPower_one] using hup 0
    · simpa only [countableKernelPower_one] using hdown 0
  | succ x => exact ⟨x + 1, by omega, hdownPath (x + 1)⟩

end ProSto.Markov
