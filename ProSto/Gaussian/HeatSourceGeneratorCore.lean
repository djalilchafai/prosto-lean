import ProSto.Gaussian.HeatSourceGeneratorTaylor

/-! The canonical Hessian trace is the classical coordinate Laplacian;
compactly supported smooth tests belong to the declared C² core. -/
open MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem sourceHeatTestCore_of_smooth {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SourceHeatTestCore n f :=
  ⟨hf.of_le (by norm_num),hc⟩

theorem sourceHeatHessian_directional {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ 2 f) (x v : HeatGeneratorSpace n) :
    deriv (deriv (fun r : ℝ => f (x+r • v))) 0 = sourceHeatHessian f x v v := by
  have he : deriv (fun r : ℝ => f (x+r • v)) =
      fun r => iteratedFDeriv ℝ 1 f (x+r • v) (fun _ => v) := by
    funext r
    simpa only [iteratedFDeriv_one_apply] using
      (hf.differentiable (by norm_num)).differentiableAt.deriv_comp_add_smul
        (x := x) (t := r) (y := v)
  rw [he]
  have hh := ContDiffAt.deriv_fderiv_add_smul (n := 1) (x := x) (t := (0:ℝ)) (y := v)
    (f := f) hf.contDiffAt
  simpa [iteratedFDeriv_two_apply,sourceHeatHessian] using hh

theorem sourceHeatTestLaplacian_coordinates {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : ContDiff ℝ 2 f) (x : HeatGeneratorSpace n) :
    sourceHeatTestLaplacian f x = ∑ i : Fin n,
      deriv (deriv (fun r : ℝ => f (x+r • ((EuclideanSpace.basisFun (Fin n) ℝ) i)))) 0 := by
  apply Finset.sum_congr rfl
  intro i hi
  exact (sourceHeatHessian_directional hf x _).symm

end ProSto.Gaussian
