import ProSto.Gaussian.HeatBorelPrintedKernel
import ProSto.Gaussian.HeatBorelConvolutionEquation

/-! Volume-preserving transport to the literal finite-coordinate convolution.
Both actual integral values and integrability are transported. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

def heatBorelPrintedSpatialDerivative {n : ℕ} (t : ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(z i)/t*heatBorelPrintedKernel n t z

def heatBorelPrintedSpatialSecond {n : ℕ} (t : ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((z i)^2/t^2-1/t)*heatBorelPrintedKernel n t z

theorem heatBorelPrintedSpatialDerivative_eq {n : ℕ} (t : ℝ) (ht : 0<t) (z : Fin n → ℝ) (i : Fin n) :
    heatBorelPrintedSpatialDerivative t z i =
      heatBorelSpatialDerivative t (WithLp.toLp 2 z) ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
  simp [heatBorelPrintedSpatialDerivative,heatBorelSpatialDerivative,
    heatBorelPrintedKernel_eq_euclidean n t ht,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]

theorem heatBorelPrintedSpatialSecond_eq {n : ℕ} (t : ℝ) (ht : 0<t) (z : Fin n → ℝ) (i : Fin n) :
    heatBorelPrintedSpatialSecond t z i =
      heatBorelSpatialSecond t (WithLp.toLp 2 z) ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
  simp [heatBorelPrintedSpatialSecond,heatBorelSpatialSecond,
    heatBorelPrintedKernel_eq_euclidean n t ht,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]

theorem heatBorelPrinted_weighted_integral_eq (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (k : (Fin n → ℝ) → ℝ) (g : HeatBorelSpace n → ℝ)
    (he : ∀ z, k z = g (WithLp.toLp 2 z)) (x : Fin n → ℝ) :
    (∫ y, f y*k (x-y)) = ∫ z : HeatBorelSpace n, f (WithLp.ofLp z)*g (WithLp.toLp 2 x-z) := by
  have hm := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun z : HeatBorelSpace n => f (WithLp.ofLp z)*g (WithLp.toLp 2 x-z))
  rw [← hm]
  apply integral_congr_ae
  filter_upwards with y
  rw [he (x-y)]
  rfl

theorem heatBorelPrinted_weighted_integrable_iff (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (k : (Fin n → ℝ) → ℝ) (g : HeatBorelSpace n → ℝ)
    (he : ∀ z, k z = g (WithLp.toLp 2 z)) (x : Fin n → ℝ) :
    Integrable (fun y => f y*k (x-y)) ↔
      Integrable (fun z : HeatBorelSpace n => f (WithLp.ofLp z)*g (WithLp.toLp 2 x-z)) := by
  have hm := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (g := fun z : HeatBorelSpace n => f (WithLp.ofLp z)*g (WithLp.toLp 2 x-z))
  have heF : (fun y => f y*k (x-y)) =
      ((fun z : HeatBorelSpace n => f (WithLp.ofLp z)*g (WithLp.toLp 2 x-z)) ∘ WithLp.toLp 2) := by
    funext y
    rw [he (x-y)]
    rfl
  rw [heF]
  exact hm

theorem heatBorelPrintedConvolution_eq_euclidean (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    heatBorelPrintedConvolution n f t x =
      heatBorelConvolution n (fun z => f (WithLp.ofLp z)) t (WithLp.toLp 2 x) :=
  heatBorelPrinted_weighted_integral_eq n f (heatBorelPrintedKernel n t) (sourceHeatKernel n t)
    (heatBorelPrintedKernel_eq_euclidean n t ht) x

theorem heatBorelPrintedConvolution_line_eq (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) (i : Fin n) :
    (fun r : ℝ => heatBorelPrintedConvolution n f t (x+r•Pi.single i 1)) =
      (fun r : ℝ => heatBorelConvolution n (fun z => f (WithLp.ofLp z)) t
        (WithLp.toLp 2 x+r•(EuclideanSpace.basisFun (Fin n) ℝ) i)) := by
  funext r
  rw [heatBorelPrintedConvolution_eq_euclidean n f t ht,heatBorel_toLp_coordinate_line]

theorem heatBorelPrintedLaplacian_eq_euclidean (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    heatBorelPrintedLaplacian n f t x =
      heatBorelConvolutionLaplacian n (fun z => f (WithLp.ofLp z)) t (WithLp.toLp 2 x) := by
  unfold heatBorelPrintedLaplacian heatBorelConvolutionLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  rw [heatBorelPrintedConvolution_line_eq n f t ht x i]
end ProSto.Gaussian
