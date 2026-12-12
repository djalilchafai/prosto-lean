import ProSto.Markov.SourceLatticeKakutaniLaplacian
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MonoidAlgebra.Defs

/-! `ch-markov.tex` lines 393–395: for the simple random walk on `ℤ^d`, the
generator `L = P - I` is the discrete Laplacian, and the discrete heat
semigroup `(Pⁿ)` is given by the multinomial law (instead of the Gaussian). -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- `∑ₛ X^{eₛ}` in the group semiring `ℕ[ℤ^d]`, `s` ranging over the `2d`
signed unit steps. -/
def heatLatticeStepPoly (d : ℕ) : AddMonoidAlgebra ℕ (Fin d → ℤ) :=
  ∑ s : Fin d × Bool, AddMonoidAlgebra.single (signedCoordinateStep s) 1

theorem heatLatticeStepPoly_pow (d n : ℕ) :
    heatLatticeStepPoly d ^ n = ∑ k ∈ Finset.univ.piAntidiag n,
      (Nat.multinomial Finset.univ k) • AddMonoidAlgebra.single
        (∑ s : Fin d × Bool, k s • signedCoordinateStep s) 1 := by
  rw [heatLatticeStepPoly, Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro k _
  rw [← nsmul_eq_mul]
  congr 1
  simp only [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one]

theorem latticeStepPoly_pow_coeff (d n : ℕ) (v : Fin d → ℤ) :
    (heatLatticeStepPoly d ^ n).coeff v = ∑ k ∈ Finset.univ.piAntidiag n,
      if (∑ s : Fin d × Bool, k s • signedCoordinateStep s) = v then Nat.multinomial Finset.univ k else 0 := by
  rw [heatLatticeStepPoly_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> simp

theorem heatSignedCoordinateStep_inj (d : ℕ) : Function.Injective (@signedCoordinateStep d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := congrFun h i
  by_cases he : i = j
  · subst j
    cases a <;> cases b <;> simp_all [signedCoordinateStep]
  · cases a <;> simp [signedCoordinateStep, he] at hi

/-- One-step transition of the simple walk as a sum over the `2d` steps. -/
theorem heatLatticeWalkStepKernel_eq_sum (d : ℕ) (hd : 0 < d) (w y : Fin d → ℤ) :
    latticeWalkStepKernel d hd w {y} =
      ∑ s : Fin d × Bool, if w = y - signedCoordinateStep s then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
  classical
  rw [latticeWalkStepKernel_displacement, latticeStepUniformLaw_atom]
  have hiff (s : Fin d × Bool) : w = y - signedCoordinateStep s ↔ signedCoordinateStep s = y - w := by
    constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  simp_rw [hiff]
  by_cases h : y - w ∈ latticeStepDirections d
  · obtain ⟨s0, -, hs0⟩ := Finset.mem_image.mp h
    rw [ite_eq_left h]
    have he (s : Fin d × Bool) : signedCoordinateStep s = y - w ↔ s = s0 := by
      rw [← hs0]; exact (heatSignedCoordinateStep_inj d).eq_iff
    simp_rw [he]
    simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [ite_eq_right]
    intro hs
    exact h (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)

/-- `Pⁿ(x,y) = (2d)^{-n} · #{step words of length n from x to y}`, in the
form of the coefficient of `X^{y-x}` in `(∑ₛ X^{eₛ})ⁿ`. -/
theorem heatLatticeWalk_power_eq_coeff (d : ℕ) (hd : 0 < d) (n : ℕ) (x y : Fin d → ℤ) :
    countableKernelPower (fun a b => latticeWalkStepKernel d hd a {b}) n x y =
      ((2 * (d : ℝ≥0∞))⁻¹) ^ n * (((heatLatticeStepPoly d ^ n).coeff (y - x) : ℕ) : ℝ≥0∞) := by
  classical
  induction n generalizing y with
  | zero =>
    simp only [countableKernelPower, pow_zero, one_mul, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : x = y
    · subst h; simp
    · have h' : (0 : Fin d → ℤ) ≠ y - x := fun e => h (sub_eq_zero.mp e.symm).symm
      simp [h, h']
  | succ n ih =>
    rw [countableKernelPower, countableKernelComp]
    simp_rw [ih, heatLatticeWalkStepKernel_eq_sum, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hp : heatLatticeStepPoly d ^ (n+1) = ∑ s : Fin d × Bool,
        heatLatticeStepPoly d ^ n * AddMonoidAlgebra.single (signedCoordinateStep s) 1 := by
      rw [pow_succ, ← Finset.mul_sum]; rfl
    rw [hp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [tsum_eq_single (y - signedCoordinateStep s)]
    · rw [ite_eq_left rfl, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_right_comm, pow_succ]
      ring
    · intro w hw
      rw [ite_eq_right hw, mul_zero]

/-- **Discrete Laplacian and discrete heat semigroup (multinomial law).**
For the simple random walk on `ℤ^d` (`d ≥ 1`) with transition `P`:
(i) the generator `L = P - I` acts on every `f` by the discrete Laplacian
`(Lf)(x) = (2d)⁻¹ ∑_{y ∼ x} f(y) - f(x)` (neighbours: `|y - x|₁ = 1`);
(ii) for every `n`, `Pⁿ(x,·)` is the law of `x + ∑ₛ Nₛ eₛ` where
`N = (Nₛ)` follows the multinomial law of parameters `n` and `(1/(2d))ₛ` over
the `2d` signed unit steps `eₛ`:
`Pⁿ(x,y) = ∑_{k, ∑ k = n, x + ∑ₛ kₛ eₛ = y} n!/∏ kₛ! · ∏ₛ (2d)^{-kₛ}`. -/
theorem source_lattice_laplacian_multinomial_heat (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let N := fun x : Fin d → ℤ => (latticeStepDirections d).image (fun v => x + v)
    (∀ x y, y ∈ N x ↔ ∑ i, (y i - x i).natAbs = 1) ∧
    (∀ (f : (Fin d → ℤ) → ℝ) x,
      HasSum (fun y => greenGeneratorEntry K x y * f y) ((2 * (d : ℝ))⁻¹ * ∑ y ∈ N x, f y - f x)) ∧
    ∀ n x y, countableKernelPower K n x y =
      ∑ k ∈ Finset.univ.piAntidiag n,
        if x + ∑ s : Fin d × Bool, k s • signedCoordinateStep s = y then
          (Nat.multinomial Finset.univ k : ℝ≥0∞) * ∏ s : Fin d × Bool, ((2 * (d : ℝ≥0∞))⁻¹) ^ (k s)
        else 0 := by
  intro K N
  have hL := lattice_kakutani_discrete_laplacian hd ({0} : Set (Fin d → ℤ))
    (Set.finite_singleton 0) (Set.singleton_nonempty 0)
  refine ⟨hL.2.2.2.1, hL.2.2.2.2, ?_⟩
  intro n x y
  rw [heatLatticeWalk_power_eq_coeff, latticeStepPoly_pow_coeff, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hsum : ∑ s, k s = n := (Finset.mem_piAntidiag.mp hk).1
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hiff : (∑ s : Fin d × Bool, k s • signedCoordinateStep s = y - x) ↔
      (x + ∑ s : Fin d × Bool, k s • signedCoordinateStep s = y) := by
    constructor <;> intro h
    · rw [h]; abel
    · rw [← h]; abel
  by_cases h : x + ∑ s : Fin d × Bool, k s • signedCoordinateStep s = y
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_comm]
  · rw [ite_eq_right (fun e => h (hiff.mp e)), ite_eq_right h]; simp

end ProSto.Markov
