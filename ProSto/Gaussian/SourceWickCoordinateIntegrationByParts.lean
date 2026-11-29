import ProSto.Gaussian.GaussianExerciseSteinForward
import ProSto.Gaussian.GaussianDensityInvertible
import ProSto.Gaussian.WickPairingWeightFibers
import ProSto.Gaussian.WickPairingCardinality
import Mathlib.MeasureTheory.Integral.Pi

/-! Integration by parts for the standard Gaussian coordinate moments
in the first Wick proof, French lines 626–631. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem scalar_power_ibp (m : ℕ) :
    (∫ x : ℝ, x ^ (m + 2) ∂gaussianReal 0 1) =
      (m + 1 : ℝ) * ∫ x : ℝ, x ^ m ∂gaussianReal 0 1 := by
  have hd : deriv (fun x : ℝ => x ^ (m + 1)) = fun x => (m + 1 : ℝ) * x ^ m := by
    funext x
    simp [deriv_fun_pow]
  have bound (k : ℕ) (x : ℝ) : |x ^ k| ≤ (1 + |x|) ^ k := by
    rw [abs_pow]
    gcongr
    linarith
  have ht : GaussianExerciseSteinTest (fun x : ℝ => x ^ (m + 1)) := by
    refine ⟨by fun_prop, ⟨1, by norm_num, m + 1, by simpa using bound (m+1)⟩, ?_⟩
    rw [hd]
    refine ⟨m + 1, by positivity, m, fun x => ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1)]
    gcongr
    exact bound m x
  have h := (gaussianExerciseStein_forward_canonical ht).2.2.2
  rw [hd, integral_const_mul] at h
  simpa only [pow_succ' _ (m + 1)] using h.symm

/-- Integrating in one coordinate removes two factors when that coordinate
occurs m+2 times. The other coordinates keep all their multiplicities. -/
theorem wick_standard_coordinate_monomial_ibp {d : ℕ} (α : Fin d → ℕ) (r : Fin d) :
    (∫ z : EuclideanSpace ℝ (Fin d), ∏ i, z i ^ (Function.update α r (α r + 2) i)
        ∂stdGaussian _) =
      (α r + 1 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d), ∏ i, z i ^ α i ∂stdGaussian _ := by
  classical
  have factor (b : Fin d → ℕ) :
      (∫ z : EuclideanSpace ℝ (Fin d), ∏ i, z i ^ b i ∂stdGaussian _) =
        ∏ i, ∫ x : ℝ, x ^ b i ∂gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
    exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ b i)
  rw [factor, factor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ (fun i => ∫ x : ℝ, x ^ α i ∂gaussianReal 0 1) (Finset.mem_univ r),
    Function.update_self, scalar_power_ibp, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem scalar_even_ibp (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 1) = Nat.doubleFactorial (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, scalar_power_ibp, ih,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast
    ring

private theorem projection_even_ibp {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (n : ℕ) :
    (∫ z, L z ^ (2*n) ∂stdGaussian _) = (Nat.doubleFactorial (2*n-1) : ℝ) *
      (∫ z, L z ^ 2 ∂stdGaussian _) ^ n := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hg : HasGaussianLaw id μ := ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
  have hL := hg.map_fun L
  have hm : (∫ z, L z ∂μ) = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  let v := (Var[L; μ]).toNNReal
  let s := Real.sqrt (v : ℝ)
  have hsq : s ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have scale : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hsq
  have hmap : μ.map L = gaussianReal 0 v := by
    simpa only [Function.comp_def, id_eq, hm] using hL.map_eq_gaussianReal
  have hv : (v : ℝ) = ∫ z, L z ^ 2 ∂μ := by
    dsimp only [v]
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_of_integral_eq_zero L.continuous.aemeasurable hm]
  change (∫ z, L z ^ (2*n) ∂μ) = _
  rw [← integral_map L.continuous.aemeasurable (f := fun x : ℝ => x ^ (2*n)) (by fun_prop),
    hmap, ← scale, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, integral_const_mul]
  rw [scalar_even_ibp, pow_mul, hsq, hv, mul_comm]

/-- The standard-coordinate identity over genuine unordered pairings. The
diagonal moment induction uses Gaussian integration by parts. Polarizing
the resulting homogeneous polynomial recovers the mixed-coordinate moments. -/
theorem wick_standard_coordinates_of_integration_by_parts {d : ℕ} (n : ℕ)
    (j : Fin (2*n) → Fin d) :
    (∫ z : EuclideanSpace ℝ (Fin d), ∏ i, z (j i) ∂stdGaussian _) =
      ∑ A : WickPairing (2*n), wickPairingWeight A (fun u v =>
        ∫ z : EuclideanSpace ℝ (Fin d), z (j u) * z (j v) ∂stdGaussian _) := by
  classical
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let L (i : Fin (2*n)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (j i)
  let C (u v : Fin (2*n)) := ∫ z, L u z * L v z ∂μ
  have hg : HasGaussianLaw id μ := ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
  have hp : wickMomentPolynomial μ id L (2*n) =
      MvPolynomial.C (Nat.doubleFactorial (2*n-1) : ℝ) * wickCovariancePolynomial C ^ n := by
    apply MvPolynomial.funext
    intro a
    rw [wickMomentPolynomial_eval id hg]
    simp only [map_mul, map_pow, wickCovariancePolynomial, MvPolynomial.eval_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X, id_eq]
    have h := projection_even_ibp (∑ i, a i • L i) n
    simp only [sum_apply, smul_apply, smul_eq_mul] at h
    have hv := wick_linearCombination_second_moment hg Finset.univ a L
    simp only [id_eq] at hv
    rw [hv] at h
    convert h using 1
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [C]
    ring
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (2*n)) ℝ =>
    p.coeff (wickSquarefreeExponent (2*n))) hp
  rw [wickMomentPolynomial_squarefree_coeff, MvPolynomial.coeff_C_mul,
    wickCovariancePolynomial_squarefree_pairings n C (fun u v => by simp [C, mul_comm])] at hcoeff
  have hcount : ((2*n).factorial : ℝ) =
      (Nat.doubleFactorial (2*n-1) : ℝ) * (n.factorial * 2^n : ℕ) := by
    exact_mod_cast (wickPairing_card n ▸ wickPairing_ordered_labeling_card n)
  rw [← mul_assoc, ← hcount] at hcoeff
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (2*n)) hcoeff

/-- The displayed identity as integrals against the explicit radial Lebesgue density. -/
theorem wick_standard_coordinate_density_integrals {d : ℕ} (n : ℕ) (j : Fin (2*n) → Fin d) :
    (∫ z : EuclideanSpace ℝ (Fin d), (∏ i, z (j i)) * standardGaussianDensityReal d z) =
      ∑ A : WickPairing (2*n), wickPairingWeight A (fun u v =>
        ∫ z : EuclideanSpace ℝ (Fin d), (z (j u) * z (j v)) * standardGaussianDensityReal d z) := by
  have h (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ z, f z ∂stdGaussian _) = ∫ z, f z * standardGaussianDensityReal d z := by
    rw [standard_gaussian_euclidean_has_density]
    change (∫ z, f z ∂volume.withDensity (fun z => ENNReal.ofReal (standardGaussianDensityReal d z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold standardGaussianDensityReal; fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
    simp_rw [ENNReal.toReal_ofReal (standardGaussianDensityReal_nonneg d _), smul_eq_mul, mul_comm]
  simpa only [h] using wick_standard_coordinates_of_integration_by_parts n j

end ProSto.Gaussian
