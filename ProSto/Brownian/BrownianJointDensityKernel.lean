import ProSto.Brownian.GaussianAffineTailIntegral

/-! The actual candidate density in bmdens(i), its support, Gaussian marginal
inner integral, and the reflection mixed-tail inner integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianJointDensitySupport : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ≤ p.1}

def brownianSupremumEndpointDensity (t : ℝ≥0) : (ℝ × ℝ) → ℝ≥0∞ :=
  brownianJointDensitySupport.indicator (fun p => ENNReal.ofReal (brownianJointGaussianKernel t p.2 p.1))

lemma measurable_brownianJointDensitySupport : MeasurableSet brownianJointDensitySupport :=
  (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_snd measurable_fst)

lemma measurable_brownianSupremumEndpointDensity (t : ℝ≥0) :
    Measurable (brownianSupremumEndpointDensity t) := by
  unfold brownianSupremumEndpointDensity
  apply Measurable.indicator _ measurable_brownianJointDensitySupport
  unfold brownianJointGaussianKernel
  fun_prop

def brownianSupremumEndpointDensityMeasure (t : ℝ≥0) : Measure (ℝ × ℝ) :=
  volume.withDensity (brownianSupremumEndpointDensity t)

lemma gaussianPDFReal_zero_neg (t : ℝ≥0) (y : ℝ) :
    gaussianPDFReal 0 t (-y) = gaussianPDFReal 0 t y := by
  simp only [gaussianPDFReal, sub_zero, neg_sq]

lemma brownianJointDensity_inner_all (t : ℝ≥0) (ht : 0 < t) (y : ℝ) :
    (∫⁻ x, brownianSupremumEndpointDensity t (x,y)) = gaussianPDF 0 t y := by
  have he : (fun x => brownianSupremumEndpointDensity t (x,y)) =
      (Ici (max 0 y)).indicator (fun x => ENNReal.ofReal (brownianJointGaussianKernel t y x)) := by
    funext x
    simp only [brownianSupremumEndpointDensity, brownianJointDensitySupport,
      Set.indicator, mem_ofPred_eq, mem_Ici, max_le_iff]
    congr 1
  rw [he, lintegral_indicator measurableSet_Ici,
    brownianJointGaussianKernel_lintegral t ht (max 0 y) y (le_max_left _ _) (le_max_right _ _)]
  rw [gaussianPDF_def]
  by_cases hy : 0 ≤ y
  · rw [max_eq_right hy]
    congr 2
    ring
  · rw [max_eq_left (le_of_not_ge hy)]
    simp only [mul_zero, zero_sub, gaussianPDFReal_zero_neg]

lemma brownianJointDensity_inner_tail (t : ℝ≥0) (ht : 0 < t)
    (a y : ℝ) (ha : 0 ≤ a) (hy : y ≤ a) :
    (∫⁻ x in Ici a, brownianSupremumEndpointDensity t (x,y)) =
      gaussianPDF 0 t (2*a-y) := by
  have he : ∀ x ∈ Ici a, brownianSupremumEndpointDensity t (x,y) =
      ENNReal.ofReal (brownianJointGaussianKernel t y x) := by
    intro x hx
    have hp : (x,y) ∈ brownianJointDensitySupport := ⟨ha.trans hx, hy.trans hx⟩
    exact Set.indicator_of_mem hp _
  rw [setLIntegral_congr_fun measurableSet_Ici he,
    brownianJointGaussianKernel_lintegral t ht a y ha hy]
  rfl

lemma gaussian_reflection_tail_lintegral (t : ℝ≥0) (ht : 0 < t) (a b : ℝ) :
    (∫⁻ y in Iic b, gaussianPDF 0 t (2*a-y)) = (gaussianReal 0 t) (Ici (2*a-b)) := by
  have himage : (fun y : ℝ => 2*a-y) '' Iic b = Ici (2*a-b) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 2*a-b ≤ 2*a-y
      change y ≤ b at hy
      linarith
    · intro hz
      refine ⟨2*a-z, ?_, ?_⟩
      · change 2*a-z ≤ b
        linarith [show 2*a-b ≤ z from hz]
      · ring
  have hderiv : ∀ y ∈ Iic b, HasDerivWithinAt (fun z : ℝ => 2*a-z) (-1) (Iic b) y := by
    intro y _
    have hh : HasDerivAt (fun z : ℝ => 2*a-z) (-1) y := by
      convert (hasDerivAt_id y).const_sub (2*a) using 1
      simp
    exact hh.hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ => 2*a-y) (Iic b) := by
    intro x _ y _ h
    linarith
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iic hderiv hinj (gaussianPDF 0 t)
  rw [himage] at hh
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hh
  rw [gaussianReal_of_var_ne_zero 0 ht.ne', withDensity_apply _ measurableSet_Ici]
  exact hh.symm
/-- The exact real-valued expression printed in bmdens(i). -/
def brownianSupremumEndpointDensityReal (t : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  (2*(2*p.1-p.2)/Real.sqrt (2*Real.pi*(t : ℝ)^3) *
    Real.exp (-((2*p.1-p.2)^2)/(2*(t : ℝ)))) *
      (if 0 ≤ p.1 ∧ p.2 ≤ p.1 then 1 else 0)

lemma brownianJointGaussianKernel_formula (t : ℝ≥0) (ht : 0 < t) (y x : ℝ) :
    brownianJointGaussianKernel t y x =
      2*(2*x-y)/Real.sqrt (2*Real.pi*(t : ℝ)^3) *
        Real.exp (-((2*x-y)^2)/(2*(t : ℝ))) := by
  have hden : Real.sqrt (2*Real.pi*(t : ℝ)^3) =
      (t : ℝ)*Real.sqrt (2*Real.pi*(t : ℝ)) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      show (t : ℝ)^3 = (t : ℝ)^2*(t : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg (t : ℝ))]
    calc
      Real.sqrt (2*Real.pi) * (Real.sqrt ((t : ℝ)^2) * Real.sqrt (t : ℝ)) =
          Real.sqrt (2*Real.pi) * ((t : ℝ) * Real.sqrt (t : ℝ)) :=
        congrArg (fun z => Real.sqrt (2*Real.pi) * (z * Real.sqrt (t : ℝ))) (Real.sqrt_sq t.property)
      _ = (t : ℝ)*(Real.sqrt (2*Real.pi)*Real.sqrt (t : ℝ)) := by ring
  unfold brownianJointGaussianKernel gaussianPDFReal
  simp only [sub_zero]
  rw [hden]
  field_simp

lemma brownianSupremumEndpointDensity_formula (t : ℝ≥0) (ht : 0 < t) :
    brownianSupremumEndpointDensity t =
      fun p => ENNReal.ofReal (brownianSupremumEndpointDensityReal t p) := by
  funext p
  by_cases hp : 0 ≤ p.1 ∧ p.2 ≤ p.1
  · simp [brownianSupremumEndpointDensity, brownianJointDensitySupport,
      Set.indicator, mem_ofPred_eq, hp, brownianSupremumEndpointDensityReal, mul_one,
      brownianJointGaussianKernel_formula t ht]
  · simp [brownianSupremumEndpointDensity, brownianJointDensitySupport,
      Set.indicator, mem_ofPred_eq, hp, brownianSupremumEndpointDensityReal, mul_zero,
      ENNReal.ofReal_zero]
end ProSto.Brownian

