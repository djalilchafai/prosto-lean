import ProSto.Gaussian.HeatBorelKernelDerivatives

/-! The literal finite-real-coordinate kernel in French150–155. The bridge
from Euclidean norm notation is pointwise, including dimension0. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

def heatBorelPrintedKernel (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i)^2)/(2*t))/(Real.sqrt (2*Real.pi*t))^n

def heatBorelPrintedConvolution (n : ℕ) (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, f y*heatBorelPrintedKernel n t (x-y)

def heatBorelPrintedLaplacian (n : ℕ) (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun r : ℝ => heatBorelPrintedConvolution n f t
    (x+r•Pi.single i 1))) 0

theorem heatBorelPrintedKernel_eq_euclidean (n : ℕ) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    heatBorelPrintedKernel n t x = sourceHeatKernel n t (WithLp.toLp 2 x) := by
  let a := 2*Real.pi*t
  have ha : 0<a := by dsimp [a]; positivity
  have hs : (Real.sqrt a)^n = a^((n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ha.le]
    congr 1
    ring
  have hi : a^(-(n:ℝ)/2) = ((Real.sqrt a)^n)⁻¹ := by
    rw [show -(n:ℝ)/2 = -((n:ℝ)/2) by ring,Real.rpow_neg ha.le,hs]
  have hn : ‖WithLp.toLp 2 x‖^2 = ∑ i, (x i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  unfold heatBorelPrintedKernel sourceHeatKernel
  change Real.exp (-(∑ i, (x i)^2)/(2*t))/(Real.sqrt a)^n =
    a^(-(n:ℝ)/2)*Real.exp (-‖WithLp.toLp 2 x‖^2/(2*t))
  rw [hi,hn]
  ring

theorem heatBorel_toLp_coordinate_line (n : ℕ) (x : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    WithLp.toLp 2 (x+r•Pi.single i 1) =
      WithLp.toLp 2 x+r•(EuclideanSpace.basisFun (Fin n) ℝ) i := by
  ext j
  simp [EuclideanSpace.basisFun_apply,Pi.single_apply]

end ProSto.Gaussian
