import ProSto.Appendices.TotalVariationSetSupremum
import ProSto.Markov.KernelIteratesAndPaths

/-!
# Countable probability laws under a stochastic transition matrix

Source: `ch-markov.tex:contraction-markov`. This supplies actual countable
law normalization and the bounded-test Fubini step from the source proof.
No finite-state or assumed interchange/normalization contract is used.
-/
noncomputable section
namespace ProSto.Markov

/-- The original countable law-vector product νP. -/
def sourceKernelLawAction {E : Type*} (K : E → E → ℝ) (ν : E → ℝ) (y : E) : ℝ :=
  ∑' x, ν x * K x y

/-- The source's countable transition average Pf. -/
def sourceCountableKernelAverage {E : Type*} (K : E → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑' y, K x y * f y

theorem sourceKernelLawAction_joint_summable
    {E : Type*} (K : E → E → ℝ) (ν : E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (hν : HasSum ν 1) (hνpos : ∀ x, 0 ≤ ν x) :
    Summable (fun p : E × E => ν p.1 * K p.1 p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hνpos p.1) (hK p.1 p.2))]
  constructor
  · exact fun x => (hrow x).summable.mul_left (ν x)
  · have he : (fun x => ∑' y, ν x * K x y) = ν := by
      funext x
      rw [tsum_mul_left, (hrow x).tsum_eq, mul_one]
    rw [he]
    exact hν.summable

theorem sourceKernelLawAction_probability
    {E : Type*} (K : E → E → ℝ) (ν : E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (hν : HasSum ν 1) (hνpos : ∀ x, 0 ≤ ν x) :
    HasSum (sourceKernelLawAction K ν) 1 ∧ ∀ y, 0 ≤ sourceKernelLawAction K ν y := by
  have hd := sourceKernelLawAction_joint_summable K ν hK hrow hν hνpos
  have hs : Summable (sourceKernelLawAction K ν) :=
    (summable_prod_of_nonneg (fun p : E × E => mul_nonneg (hνpos p.2) (hK p.2 p.1))).mp
      hd.prod_symm |>.2
  have he : (∑' y, sourceKernelLawAction K ν y) = 1 := by
    unfold sourceKernelLawAction
    rw [hd.tsum_comm]
    simp_rw [tsum_mul_left, fun x => (hrow x).tsum_eq, mul_one]
    exact hν.tsum_eq
  exact ⟨he ▸ hs.hasSum, fun y => tsum_nonneg (fun x => mul_nonneg (hνpos x) (hK x y))⟩

theorem sourceCountableKernelAverage_bounded
    {E : Type*} (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (f : E → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    ∀ x, |sourceCountableKernelAverage K f x| ≤ 1 := by
  intro x
  have hb (y : E) : ‖K x y * f y‖ ≤ K x y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x y)]
    exact (mul_le_mul_of_nonneg_left (hf y) (hK x y)).trans_eq (mul_one _)
  have hs : Summable (fun y => K x y * f y) :=
    Summable.of_norm_bounded (hrow x).summable hb
  change |∑' y, K x y * f y| ≤ 1
  calc
    |∑' y, K x y * f y| ≤ ∑' y, ‖K x y * f y‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' y, K x y := Summable.tsum_le_tsum hb hs.norm (hrow x).summable
    _ = 1 := (hrow x).tsum_eq

/-- The source bounded-test Fubini identity for the actual countable νP. -/
theorem sourceKernelLawAction_pairing
    {E : Type*} (K : E → E → ℝ) (ν : E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (hν : HasSum ν 1) (hνpos : ∀ x, 0 ≤ ν x)
    (f : E → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    ProSto.Appendices.countablePairing (sourceKernelLawAction K ν) f =
      ProSto.Appendices.countablePairing ν (sourceCountableKernelAverage K f) := by
  have hd := sourceKernelLawAction_joint_summable K ν hK hrow hν hνpos
  have ht : Summable (fun p : E × E => ν p.1 * K p.1 p.2 * f p.2) := by
    apply Summable.of_norm_bounded hd
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hνpos p.1) (hK p.1 p.2))]
    exact (mul_le_mul_of_nonneg_left (hf p.2)
      (mul_nonneg (hνpos p.1) (hK p.1 p.2))).trans_eq (mul_one _)
  unfold ProSto.Appendices.countablePairing sourceKernelLawAction sourceCountableKernelAverage
  simp_rw [← tsum_mul_right]
  rw [ht.tsum_comm]
  simp_rw [mul_assoc, tsum_mul_left]

end ProSto.Markov
