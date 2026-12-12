import ProSto.Poisson.PoissonBusParadoxCountVariance
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Actual Poisson-law fourth integrability, including rate zero. This is a
primitive-law prerequisite for the increment-only English QV countermodel;
no fourth-moment or exponential-integrability contract is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem qvPoisson_integrable_exp (r : ℝ≥0) :
    Integrable (fun n : ℕ => Real.exp (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have he (n : ℕ) : Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)*‖Real.exp (n:ℝ)‖ =
      Real.exp (-(r:ℝ))*(((r:ℝ)*Real.exp 1)^n/(n.factorial:ℝ)) := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hx : Real.exp (n:ℝ) = (Real.exp 1)^n := by rw [← Real.exp_natCast_mul];simp
    rw [hx,mul_pow]
    ring
  simp_rw [he]
  exact (Real.summable_pow_div_factorial ((r:ℝ)*Real.exp 1)).mul_left _

theorem qvPoisson_integrable_fourth (r : ℝ≥0) :
    Integrable (fun n : ℕ => |(n:ℝ)|^4) (poissonMeasure r) := by
  apply ((qvPoisson_integrable_exp r).const_mul (24:ℝ)).mono' (by fun_prop)
  apply Eventually.of_forall
  intro n
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n : (0:ℝ) ≤ n) 4
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_of_nonneg (Nat.cast_nonneg n)]
  nlinarith

theorem qvPoisson_memLp_four (r : ℝ≥0) :
    MemLp (id : ℝ → ℝ) 4 (realPoissonUnitLaw r) := by
  have hi : Integrable (fun x : ℝ => |x|^4) (realPoissonUnitLaw r) := by
    rw [realPoissonUnitLaw]
    apply (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => |x|^4)
      (by fun_prop) (by fun_prop)).mpr
    exact qvPoisson_integrable_fourth r
  have hf : MemLp (fun x : ℝ => ‖x‖^(4:ℝ)) 1 (realPoissonUnitLaw r) := by
    rw [memLp_one_iff_integrable]
    simpa only [Real.norm_eq_abs,Real.rpow_ofNat] using hi
  have hh := (memLp_norm_rpow_iff (μ := realPoissonUnitLaw r) (p := (4:ℝ≥0∞)) (q := (4:ℝ≥0∞))
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable (by norm_num) (by norm_num))
  apply hh.mp
  have h44 : (4:ℝ≥0∞)/4=1 := ENNReal.div_self (by norm_num) (by norm_num)
  simpa only [h44,ENNReal.toReal_ofNat,id_eq] using hf

end ProSto.Brownian
