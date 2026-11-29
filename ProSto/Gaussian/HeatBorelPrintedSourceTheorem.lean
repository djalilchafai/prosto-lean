import ProSto.Gaussian.HeatBorelPrintedConvolutionTransport

/-! French159–164: the heat equation for every bounded Borel real function,
with the literal p_t and finite real coordinates. The derivatives are genuine
ordinary derivatives and the diagonal second derivatives are independently
proved to exist. No conditional-expectation version is claimed here. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelPrinted_integrable (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    Integrable (fun y => f y*heatBorelPrintedKernel n t (x-y)) := by
  apply (heatBorelPrinted_weighted_integrable_iff n f (heatBorelPrintedKernel n t) (sourceHeatKernel n t)
    (heatBorelPrintedKernel_eq_euclidean n t ht) x).mpr
  exact heatBorelConvolution_integrable _ (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
    M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x)

theorem heatBorelPrinted_hasDerivAt_coordinate (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun r : ℝ => heatBorelPrintedConvolution n f t (x+r•Pi.single i 1))
      (∫ y, f y*heatBorelPrintedSpatialDerivative t (x-y) i) 0 := by
  rw [heatBorelPrintedConvolution_line_eq n f t ht x i,
    heatBorelPrinted_weighted_integral_eq n f
      (fun z : Fin n → ℝ => heatBorelPrintedSpatialDerivative t z i)
      (fun z : HeatBorelSpace n => heatBorelSpatialDerivative t z ((EuclideanSpace.basisFun (Fin n) ℝ) i))
      (fun z => heatBorelPrintedSpatialDerivative_eq t ht z i) x]
  exact heatBorelConvolution_hasDerivAt_line_zero _ (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
    M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x) _ (by simp)

theorem heatBorelPrinted_second_hasDerivAt_coordinate (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (deriv (fun r : ℝ => heatBorelPrintedConvolution n f t (x+r•Pi.single i 1)))
      (∫ y, f y*heatBorelPrintedSpatialSecond t (x-y) i) 0 := by
  rw [heatBorelPrintedConvolution_line_eq n f t ht x i,
    heatBorelPrinted_weighted_integral_eq n f
      (fun z : Fin n → ℝ => heatBorelPrintedSpatialSecond t z i)
      (fun z : HeatBorelSpace n => heatBorelSpatialSecond t z ((EuclideanSpace.basisFun (Fin n) ℝ) i))
      (fun z => heatBorelPrintedSpatialSecond_eq t ht z i) x]
  exact heatBorelConvolution_second_hasDerivAt _ (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
    M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x) _ (by simp)

theorem heatBorelPrinted_spatial_derivatives_integrable (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) (i : Fin n) :
    Integrable (fun y => f y*heatBorelPrintedSpatialDerivative t (x-y) i) ∧
      Integrable (fun y => f y*heatBorelPrintedSpatialSecond t (x-y) i) := by
  constructor
  · apply (heatBorelPrinted_weighted_integrable_iff n f
      (fun z : Fin n → ℝ => heatBorelPrintedSpatialDerivative t z i)
      (fun z : HeatBorelSpace n => heatBorelSpatialDerivative t z ((EuclideanSpace.basisFun (Fin n) ℝ) i))
      (fun z => heatBorelPrintedSpatialDerivative_eq t ht z i) x).mpr
    exact heatBorelSpatialDerivative_integrable _ (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
      M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x) _ (by simp)
  · apply (heatBorelPrinted_weighted_integrable_iff n f
      (fun z : Fin n → ℝ => heatBorelPrintedSpatialSecond t z i)
      (fun z : HeatBorelSpace n => heatBorelSpatialSecond t z ((EuclideanSpace.basisFun (Fin n) ℝ) i))
      (fun z => heatBorelPrintedSpatialSecond_eq t ht z i) x).mpr
    exact heatBorelSpatialSecond_integrable _ (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
      M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x) _ (by simp)

theorem heatBorelPrinted_heatEquation (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => heatBorelPrintedConvolution n f s x)
      ((1/2:ℝ)*heatBorelPrintedLaplacian n f t x) t := by
  have he := heatBorelConvolution_heatEquation (fun z => f (WithLp.ofLp z))
    (hf.comp (MeasurableEquiv.toLp 2 _).symm.measurable) M (fun z => hb (WithLp.ofLp z)) t ht (WithLp.toLp 2 x)
  rw [← heatBorelPrintedLaplacian_eq_euclidean n f t ht x] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact heatBorelPrintedConvolution_eq_euclidean n f s hs x

theorem heatBorelPrinted_dimension_zero (f : (Fin 0 → ℝ) → ℝ) (t : ℝ) (x : Fin 0 → ℝ) :
    heatBorelPrintedConvolution 0 f t x = f 0 ∧ heatBorelPrintedLaplacian 0 f t x = 0 := by
  constructor
  · unfold heatBorelPrintedConvolution
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp [heatBorelPrintedKernel]
  · simp [heatBorelPrintedLaplacian]

theorem heatBorel_bounded_borel_full_source (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (hb : ∃ M : ℝ, ∀ y, |f y|≤M) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    Integrable (fun y => f y*heatBorelPrintedKernel n t (x-y)) ∧
    HasDerivAt (fun s : ℝ => heatBorelPrintedConvolution n f s x)
      ((1/2:ℝ)*heatBorelPrintedLaplacian n f t x) t ∧
    deriv (fun s : ℝ => heatBorelPrintedConvolution n f s x) t =
      (1/2:ℝ)*heatBorelPrintedLaplacian n f t x ∧
    ∀ i : Fin n,
      Integrable (fun y => f y*heatBorelPrintedSpatialDerivative t (x-y) i) ∧
      Integrable (fun y => f y*heatBorelPrintedSpatialSecond t (x-y) i) ∧
      HasDerivAt (fun r : ℝ => heatBorelPrintedConvolution n f t (x+r•Pi.single i 1))
        (∫ y, f y*heatBorelPrintedSpatialDerivative t (x-y) i) 0 ∧
      HasDerivAt (deriv (fun r : ℝ => heatBorelPrintedConvolution n f t (x+r•Pi.single i 1)))
        (∫ y, f y*heatBorelPrintedSpatialSecond t (x-y) i) 0 := by
  obtain ⟨M,hM⟩ := hb
  have he := heatBorelPrinted_heatEquation n f hf M hM t ht x
  refine ⟨heatBorelPrinted_integrable n f hf M hM t ht x,he,he.deriv,?_⟩
  intro i
  exact ⟨(heatBorelPrinted_spatial_derivatives_integrable n f hf M hM t ht x i).1,
    (heatBorelPrinted_spatial_derivatives_integrable n f hf M hM t ht x i).2,
    heatBorelPrinted_hasDerivAt_coordinate n f hf M hM t ht x i,
    heatBorelPrinted_second_hasDerivAt_coordinate n f hf M hM t ht x i⟩
end ProSto.Gaussian
