import ProSto.Markov.CanonicalReturnProbabilityGreen

/-!
# Green comparison along a positive transition path

Source: `ch-markov.tex`, kernel composition 304–323, communicating classes
864–906, and the recurrent/transient alternatives used by `inv-irr`.
The right-power semigroup formula compares diagonal visits at x followed by
a fixed positive path x→y with visits to y. Thus finite incoming Green
potential at y forces finite diagonal potential at every state leading to y.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

/-- Associativity of countable nonnegative kernel composition (Tonelli). -/
theorem greenCountableKernelComp_assoc (K L M : E → E → ℝ≥0∞) (x y : E) :
    countableKernelComp (countableKernelComp K L) M x y =
      countableKernelComp K (countableKernelComp L M) x y := by
  unfold countableKernelComp
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro z
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  exact mul_assoc _ _ _

/-- The source semigroup identity for right kernel powers. -/
theorem greenCountableKernelPower_add [DecidableEq E]
    (K : E → E → ℝ≥0∞) (n m : ℕ) :
    countableKernelPower K (n + m) =
      countableKernelComp (countableKernelPower K n) (countableKernelPower K m) := by
  induction m with
  | zero =>
    funext x y
    simp [countableKernelComp, countableKernelPower, mul_ite]
  | succ m ih =>
    rw [Nat.add_succ, countableKernelPower, ih]
    funext x y
    exact greenCountableKernelComp_assoc (countableKernelPower K n)
      (countableKernelPower K m) K x y

variable [Countable E] [DecidableEq E]

/-- A fixed positive path following each visit at x bounds its diagonal
Green potential by the incoming potential at y. -/
theorem kernelGreenPotential_diag_mul_power_le
    (K : E → E → ℝ≥0∞) (x y : E) (m : ℕ) :
    kernelGreenPotential K x x * countableKernelPower K m x y ≤
      kernelGreenPotential K x y := by
  have hterm (n : ℕ) : countableKernelPower K n x x * countableKernelPower K m x y ≤
      countableKernelPower K (n + m) x y := by
    rw [greenCountableKernelPower_add]
    change _ ≤ ∑' z, countableKernelPower K n x z * countableKernelPower K m z y
    exact ENNReal.le_tsum (f := fun z =>
      countableKernelPower K n x z * countableKernelPower K m z y) x
  calc
    kernelGreenPotential K x x * countableKernelPower K m x y =
        ∑' n : ℕ, countableKernelPower K n x x * countableKernelPower K m x y :=
      ENNReal.tsum_mul_right.symm
    _ ≤ ∑' n : ℕ, countableKernelPower K (n + m) x y := ENNReal.tsum_le_tsum hterm
    _ ≤ kernelGreenPotential K x y :=
      ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
        (fun n => countableKernelPower K n x y)

/-- Finite incoming Green potential transfers to the diagonal whenever x
can lead to y with positive probability in a finite time. -/
theorem kernelGreenPotential_diag_finite_of_entry_finite_of_accessible
    (K : E → E → ℝ≥0∞) (x y : E)
    (hfinite : kernelGreenPotential K x y ≠ ⊤)
    (haccess : ∃ m : ℕ, 0 < countableKernelPower K m x y) :
    kernelGreenPotential K x x ≠ ⊤ := by
  obtain ⟨m, hm⟩ := haccess
  intro htop
  have h := kernelGreenPotential_diag_mul_power_le K x y m
  rw [htop, ENNReal.top_mul (ne_of_gt hm)] at h
  exact hfinite (top_le_iff.mp h)

end ProSto.Markov
