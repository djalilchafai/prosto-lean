import ProSto.Markov.CanonicalReturnProbabilityGreen

/-!
# A strict superharmonic defect bounds diagonal Green potential

Supplementary proof tool for the outward reflected nearest-neighbor example
witnessing the one-dimensional transient invariant cone in `inv-irr`.
If `h=Kh+δ1_x` and h(x) is finite with δ>0, finite kernel-power energy
identities bound every partial diagonal occupation sum by h(x)/δ. The Green
potential is therefore finite. The actual reflected kernel and harmonic
function are instantiated separately; the Green conclusion is not assumed.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

/-- A positive strict defect at x and finite h(x) force a finite diagonal
potential. This is the elementary finite-time superharmonic energy argument. -/
theorem kernelGreen_diag_finite_of_strict_harmonic_defect
    (K : E → E → ℝ≥0∞) (h : E → ℝ≥0∞) (x : E) (δ : ℝ≥0∞)
    (hδ : 0 < δ) (hfinite : h x ≠ ⊤)
    (hdefect : ∀ z, (∑' y, K z y * h y) + (if z = x then δ else 0) = h z) :
    kernelGreenPotential K x x ≠ ⊤ := by
  let energy : ℕ → ℝ≥0∞ := fun n => ∑' z, countableKernelPower K n x z * h z
  have hstep (n : ℕ) : energy (n + 1) + δ * countableKernelPower K n x x = energy n := by
    have hadvance : energy (n + 1) =
        ∑' z, countableKernelPower K n x z * (∑' y, K z y * h y) := by
      change (∑' y, (∑' z, countableKernelPower K n x z * K z y) * h y) = _
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro z
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      exact mul_assoc _ _ _
    have hdelta : (∑' z, countableKernelPower K n x z * (if z = x then δ else 0)) =
        δ * countableKernelPower K n x x := by
      simp [mul_comm]
    calc
      energy (n + 1) + δ * countableKernelPower K n x x =
          (∑' z, countableKernelPower K n x z * (∑' y, K z y * h y)) +
            (∑' z, countableKernelPower K n x z * (if z = x then δ else 0)) := by
        rw [hadvance, hdelta]
      _ = ∑' z, (countableKernelPower K n x z * (∑' y, K z y * h y) +
          countableKernelPower K n x z * (if z = x then δ else 0)) := ENNReal.tsum_add.symm
      _ = ∑' z, countableKernelPower K n x z *
          ((∑' y, K z y * h y) + (if z = x then δ else 0)) := by
        apply tsum_congr
        intro z
        exact (mul_add _ _ _).symm
      _ = energy n := by simp_rw [hdefect]; rfl
  have hpartial (n : ℕ) : energy n + δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) = h x := by
    induction n with
    | zero => simp [energy, countableKernelPower, ite_mul]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc
        energy (n + 1) + (δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) +
            δ * countableKernelPower K n x x) =
            (energy (n + 1) + δ * countableKernelPower K n x x) +
              δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) := by ac_rfl
        _ = energy n + δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) := by rw [hstep n]
        _ = h x := ih
  have hbound : δ * kernelGreenPotential K x x ≤ h x := by
    change δ * (∑' n, countableKernelPower K n x x) ≤ h x
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    rw [← Finset.mul_sum]
    calc
      δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) ≤
          energy n + δ * (∑ k ∈ Finset.range n, countableKernelPower K k x x) := le_add_left le_rfl
      _ = h x := hpartial n
  intro htop
  rw [htop, ENNReal.mul_top (ne_of_gt hδ)] at hbound
  exact hfinite (top_le_iff.mp hbound)

end ProSto.Markov
