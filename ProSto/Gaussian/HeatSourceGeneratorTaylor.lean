import ProSto.Gaussian.HeatSourceGaussianQuadratic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual second-order Taylor remainder on the classical compactly
supported C² test core of the heat generator. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

abbrev SourceHeatTestCore (n : ℕ) (f : HeatGeneratorSpace n → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f

def sourceHeatHessian {n : ℕ} (f : HeatGeneratorSpace n → ℝ)
    (x : HeatGeneratorSpace n) : HeatGeneratorSpace n →L[ℝ] HeatGeneratorSpace n →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

def sourceHeatTestLaplacian {n : ℕ} (f : HeatGeneratorSpace n → ℝ)
    (x : HeatGeneratorSpace n) : ℝ :=
  ∑ i : Fin n, sourceHeatHessian f x ((EuclideanSpace.basisFun (Fin n) ℝ) i)
    ((EuclideanSpace.basisFun (Fin n) ℝ) i)

def sourceHeatTaylorRemainder {n : ℕ} (f : HeatGeneratorSpace n → ℝ)
    (x y z : HeatGeneratorSpace n) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1-s) * sourceHeatHessian f (x+s • y) z z

theorem sourceHeatHessian_continuous {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (sourceHeatHessian f) := by
  exact ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuous

theorem sourceHeatHessian_bounded {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sourceHeatHessian f x‖ ≤ C := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ 2 f) := hf.2.iteratedFDeriv 2
  have hcont : Continuous (iteratedFDeriv ℝ 2 f) :=
    hf.1.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨C,hC⟩ := hcont.bounded_above_of_compact_support hc
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  have he : ‖sourceHeatHessian f x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [sourceHeatHessian, ← norm_iteratedFDeriv_one (fderiv ℝ f),
      norm_iteratedFDeriv_fderiv]
  rw [he]
  exact (hC x).trans (le_max_left _ _)

theorem sourceHeatTaylor_identity {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : HeatGeneratorSpace n) :
    f (x+y) = f x + fderiv ℝ f x y + sourceHeatTaylorRemainder f x y y := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := y)
    (n := 1) (fun s hs => hf.contDiffAt)
  simpa [Finset.sum_range_succ,iteratedFDeriv_two_apply,
    sourceHeatTaylorRemainder,sourceHeatHessian,smul_eq_mul] using h

theorem sourceHeatHessian_apply_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    {C : ℝ} (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C) (x z : HeatGeneratorSpace n) :
    ‖sourceHeatHessian f x z z‖ ≤ C * ‖z‖^2 := by
  calc _ ≤ ‖sourceHeatHessian f x z‖ * ‖z‖ := (sourceHeatHessian f x z).le_opNorm z
       _ ≤ (‖sourceHeatHessian f x‖ * ‖z‖) * ‖z‖ :=
         mul_le_mul_of_nonneg_right ((sourceHeatHessian f x).le_opNorm z) (norm_nonneg _)
       _ ≤ (C * ‖z‖) * ‖z‖ := by gcongr; exact hC x
       _ = _ := by ring

theorem sourceHeatTaylorRemainder_continuous {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ 2 f) (x : HeatGeneratorSpace n) :
    Continuous (fun p : HeatGeneratorSpace n × HeatGeneratorSpace n =>
      sourceHeatTaylorRemainder f x p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_const.sub continuous_snd |>.mul
    (((sourceHeatHessian_continuous hf).comp (by fun_prop)).clm_apply
      continuous_fst.snd |>.clm_apply continuous_fst.snd)

theorem sourceHeatTaylorRemainder_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C)
    (x y z : HeatGeneratorSpace n) :
    ‖sourceHeatTaylorRemainder f x y z‖ ≤ C * ‖z‖^2 := by
  change ‖∫ s in (0:ℝ)..1, (1-s)*sourceHeatHessian f (x+s • y) z z‖ ≤ _
  have hb : ∀ s ∈ Set.uIoc (0:ℝ) 1,
      ‖(1-s)*sourceHeatHessian f (x+s • y) z z‖ ≤ C*‖z‖^2 := by
    intro s hs
    have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hs
    calc ‖(1-s)*sourceHeatHessian f (x+s • y) z z‖
        = |1-s| * ‖sourceHeatHessian f (x+s • y) z z‖ := norm_mul _ _
         _ ≤ 1 * (C*‖z‖^2) := by
           apply mul_le_mul
           · rw [abs_of_nonneg (by linarith [hs'.2])]; linarith [hs'.1]
           · exact sourceHeatHessian_apply_bound hC _ _
           · exact norm_nonneg _
           · positivity
         _ = _ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem sourceHeatTaylorRemainder_zero {n : ℕ} (f : HeatGeneratorSpace n → ℝ)
    (x z : HeatGeneratorSpace n) :
    sourceHeatTaylorRemainder f x 0 z = (1/2:ℝ)*sourceHeatHessian f x z z := by
  simp only [sourceHeatTaylorRemainder,smul_zero,add_zero]
  rw [intervalIntegral.integral_mul_const]
  have hi : (∫ s in (0:ℝ)..1, 1-s) = (1/2:ℝ) := by
    rw [intervalIntegral.integral_sub
      (f := fun s : ℝ => (1:ℝ)) (g := fun s : ℝ => s)
      (continuous_const.intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  rw [hi]

end ProSto.Gaussian
