import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ProSto.Gaussian.CramerGaussianComplexFactorization

/-! A normalized entire logarithm, constructed from a holomorphic primitive.
Nonvanishing for the Gaussian-summand application is a proved consequence of
independence, not an extra hypothesis on the random variables.
-/

open MeasureTheory ProbabilityTheory Filter

namespace ProSto.Gaussian

theorem cramerGaussian_exists_entire_logarithm {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∀ z, f z ≠ 0) (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ ∀ z, Complex.exp (g z) = f z := by
  have hquot : Differentiable ℂ (fun z ↦ deriv f z / f z) := hf.deriv.div hf hne
  obtain ⟨g, hg0, hg⟩ := hquot.isExactOn_univ.with_val_at 0 0
  have hg' (z : ℂ) : HasDerivAt g (deriv f z / f z) z := hg z (Set.mem_univ z)
  have hdg : Differentiable ℂ g := fun z ↦ (hg' z).differentiableAt
  have hprod (z : ℂ) : HasDerivAt (fun z ↦ f z * Complex.exp (-g z)) 0 z := by
    convert (hf z).hasDerivAt.mul ((hg' z).neg.cexp) using 1
    field_simp [hne z]
    <;> ring
  have hconst (z : ℂ) : f z * Complex.exp (-g z) = 1 := by
    have hc := is_const_of_deriv_eq_zero
      (fun z ↦ (hprod z).differentiableAt) (fun z ↦ (hprod z).deriv) z 0
    simpa [hg0, h0] using hc
  refine ⟨g, hdg, hg0, fun z ↦ ?_⟩
  have hh := congrArg (fun w : ℂ ↦ w * Complex.exp (g z)) (hconst z)
  simpa only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one, one_mul] using hh.symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cramerGaussian_summands_entire_logarithms
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z, Complex.exp (g z) = complexMGF X P z) ∧
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      ∀ z, Complex.exp (g z) = complexMGF Y P z) := by
  obtain ⟨hL, hR⟩ := cramerGaussian_complexMGF_entire hX hY hXY hS
  constructor
  · exact cramerGaussian_exists_entire_logarithm (fun z ↦ (hL z).differentiableAt)
      (fun z ↦ (cramerGaussian_complexMGF_ne_zero hX hY hXY hS z).1)
      (by simp [complexMGF])
  · exact cramerGaussian_exists_entire_logarithm (fun z ↦ (hR z).differentiableAt)
      (fun z ↦ (cramerGaussian_complexMGF_ne_zero hX hY hXY hS z).2)
      (by simp [complexMGF])

end ProSto.Gaussian
