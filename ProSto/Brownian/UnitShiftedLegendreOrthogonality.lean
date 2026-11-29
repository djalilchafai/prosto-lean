import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Polynomial.Sequence
import ProSto.Brownian.SourcePrembHilbertConstruction

/-! Orthogonality of the actual shifted Legendre polynomials on [0,1],
using Rodrigues' identity and repeated integration by parts. -/
open MeasureTheory Polynomial
open scoped Polynomial
noncomputable section
namespace ProSto.Brownian

def unitShiftedLegendre (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

theorem unitShiftedLegendre_degree (n : ℕ) : (unitShiftedLegendre n).degree = n := by
  rw [unitShiftedLegendre, degree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective), degree_shiftedLegendre]

private def rodriguesWeight (n : ℕ) : ℝ[X] := X^n * (1-X)^n

private theorem rodrigues_identity (n : ℕ) :
    (n.factorial : ℝ[X]) * unitShiftedLegendre n = derivative^[n] (rodriguesWeight n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simpa [unitShiftedLegendre, rodriguesWeight, ← iterate_derivative_map] using h

private theorem vanished_derivative {q w : ℝ[X]} {x : ℝ} {n k : ℕ}
    (hq : q ^ n ∣ w) (hx : q.eval x = 0) (hk : k < n) :
    (derivative^[k] w).eval x = 0 := by
  obtain ⟨u,hu⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd k hq
  rw [hu, eval_mul, eval_pow, hx, zero_pow (by omega : n-k ≠ 0), zero_mul]

private theorem transfer_derivatives (n k : ℕ) (hk : k ≤ n) (p : ℝ[X]) :
    (∫ x in (0 : ℝ)..1, p.eval x * (derivative^[k] (rodriguesWeight n)).eval x) =
      (-1 : ℝ)^k * ∫ x in (0 : ℝ)..1, (derivative^[k] p).eval x * (rodriguesWeight n).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    let v := derivative^[k] (rodriguesWeight n)
    have hv0 : v.eval 0 = 0 :=
      vanished_derivative (q := X) (dvd_mul_right _ _) (by simp) (by omega : k < n)
    have hv1 : v.eval 1 = 0 :=
      vanished_derivative (q := 1-X) (dvd_mul_left _ _) (by simp) (by omega : k < n)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) p.continuous.continuousOn v.continuous.continuousOn
      (fun x _ => p.hasDerivAt x) (fun x _ => v.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
      (v.derivative.continuous.intervalIntegrable 0 1)
    rw [hv0, hv1] at h
    rw [Function.iterate_succ_apply' _ k (rodriguesWeight n)]
    change (∫ x in (0 : ℝ)..1, p.eval x * (derivative v).eval x) = _
    rw [h, show (∫ x in (0:ℝ)..1, p.derivative.eval x*v.eval x) = _ from
      ih (by omega) p.derivative, Function.iterate_succ_apply, pow_succ]
    ring

/-- A shifted Legendre polynomial is orthogonal to every polynomial of
strictly smaller degree with respect to the source's unweighted time integral. -/
theorem unitShiftedLegendre_orthogonal_lower (n : ℕ) (p : ℝ[X]) (hp : p.degree < n) :
    (∫ x in (0 : ℝ)..1, p.eval x * (unitShiftedLegendre n).eval x) = 0 := by
  have ht := transfer_derivatives n n le_rfl p
  rw [iterate_derivative_eq_zero_of_degree_lt hp] at ht
  simp only [eval_zero, zero_mul, intervalIntegral.integral_zero, mul_zero] at ht
  rw [← rodrigues_identity] at ht
  simp only [eval_mul, eval_natCast] at ht
  have he := intervalIntegral.integral_const_mul (μ := (volume : Measure ℝ))
    (a := (0:ℝ)) (b := 1) (n.factorial:ℝ) (fun x => p.eval x*(unitShiftedLegendre n).eval x)
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  apply (mul_eq_zero.mp ?_).resolve_left hn
  rw [← he]
  convert ht using 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

end ProSto.Brownian
