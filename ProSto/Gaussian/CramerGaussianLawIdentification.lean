import ProSto.Gaussian.CramerGaussianQuadraticLogarithm

/-! Identifying a quadratic exponential complex MGF by its actual first and
second moments. This lemma is applied only after deriving the representation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ProSto.Gaussian

theorem cramerGaussian_quadratic_exp_hasDerivAt (A B z : ℂ) :
    HasDerivAt (fun z : ℂ ↦ Complex.exp (A * z + B * z ^ 2))
      ((A + 2 * B * z) * Complex.exp (A * z + B * z ^ 2)) z := by
  convert (((hasDerivAt_const z A).mul (hasDerivAt_id z)).add
    ((hasDerivAt_const z B).mul ((hasDerivAt_id z).pow 2))).cexp using 1 <;> dsimp <;> ring

theorem cramerGaussian_quadratic_exp_deriv_zero (A B : ℂ) :
    deriv (fun z : ℂ ↦ Complex.exp (A * z + B * z ^ 2)) 0 = A := by
  simpa using (cramerGaussian_quadratic_exp_hasDerivAt A B 0).deriv

theorem cramerGaussian_quadratic_exp_second_deriv_zero (A B : ℂ) :
    iteratedDeriv 2 (fun z : ℂ ↦ Complex.exp (A * z + B * z ^ 2)) 0 =
      2 * B + A ^ 2 := by
  have hd : deriv (fun z : ℂ ↦ Complex.exp (A * z + B * z ^ 2)) =
      fun z ↦ (A + 2 * B * z) * Complex.exp (A * z + B * z ^ 2) :=
    funext fun z ↦ (cramerGaussian_quadratic_exp_hasDerivAt A B z).deriv
  have hlin : HasDerivAt (fun z : ℂ ↦ A + 2 * B * z) (2 * B) 0 := by
    convert (hasDerivAt_const 0 A).add
      ((hasDerivAt_const 0 (2 * B)).mul (hasDerivAt_id 0)) using 1
    · funext z
      dsimp
    · dsimp
      ring
  have hsecond := (hlin.fun_mul (cramerGaussian_quadratic_exp_hasDerivAt A B 0)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  simpa [pow_two] using hsecond

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℝ}

theorem cramerGaussian_complexMGF_quadratic_identification
    (hX : AEMeasurable X P) (h2 : MemLp X 2 P)
    (hexp : integrableExpSet X P = Set.univ) {A B : ℂ}
    (hform : ∀ z, complexMGF X P z = Complex.exp (A * z + B * z ^ 2)) :
    HasGaussianLaw X P := by
  have hfun : complexMGF X P = fun z ↦ Complex.exp (A * z + B * z ^ 2) := funext hform
  have hm1 : deriv (complexMGF X P) 0 = (∫ ω, X ω ∂P : ℝ) := by
    have hd := iteratedDeriv_complexMGF (X := X) (μ := P) (z := 0) (by simp [hexp]) 1
    simpa [iteratedDeriv_one, integral_complex_ofReal] using hd
  have hm2 : iteratedDeriv 2 (complexMGF X P) 0 = (∫ ω, X ω ^ 2 ∂P : ℝ) := by
    have hd := iteratedDeriv_complexMGF (X := X) (μ := P) (z := 0) (by simp [hexp]) 2
    simpa only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal] using hd
  have hA : A = (∫ ω, X ω ∂P : ℝ) := by
    rw [hfun, cramerGaussian_quadratic_exp_deriv_zero] at hm1
    exact hm1
  have hB : B = (Var[X; P] : ℂ) / 2 := by
    rw [hfun, cramerGaussian_quadratic_exp_second_deriv_zero, hA] at hm2
    have hv := variance_eq_sub h2
    have hv' := congrArg (fun r : ℝ ↦ (r : ℂ)) hv
    simp only [Complex.ofReal_sub, Complex.ofReal_pow] at hv'
    change (Var[X; P] : ℂ) = (∫ ω, X ω ^ 2 ∂P : ℝ) - (∫ ω, X ω ∂P : ℝ) ^ 2 at hv'
    linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hm2 - (1 / 2 : ℂ) * hv'
  have heq : P.map X = gaussianReal (∫ ω, X ω ∂P) (Var[X; P]).toNNReal := by
    apply Measure.ext_of_charFun
    ext t
    have hcomp : complexMGF id (P.map X) (t * Complex.I) =
        complexMGF id (gaussianReal (∫ ω, X ω ∂P) (Var[X; P]).toNNReal)
          (t * Complex.I) := by
      rw [complexMGF_id_map hX, hform, complexMGF_id_gaussianReal, hA, hB]
      congr 1
      simp only [Real.coe_toNNReal _ (variance_nonneg X P)]
      ring
    simpa only [complexMGF_id_mul_I] using hcomp
  exact (show HasLaw X (gaussianReal (∫ ω, X ω ∂P) (Var[X; P]).toNNReal) P from
    ⟨hX, heq⟩).hasGaussianLaw

end ProSto.Gaussian
