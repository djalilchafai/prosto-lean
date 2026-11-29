import ProSto.Gaussian.SourceGaussianARExamWeightedComparison
import ProSto.Gaussian.SourceGaussianARThreePointConditionalLaw

/-! The Gaussian AR(1) midterm, questions 3.a and 3.b. The conditional
product law is valid, but the unconditioned innovation substitution printed
in its solution changes the first conditional variance. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix
noncomputable section
namespace ProSto.Gaussian

/-- A regular conditional version specified at every observed value. -/
def gaussianARExamThreePointKernel (θ : ℝ) : Kernel ℝ (ℝ × ℝ) :=
  regressionShiftKernel (fun x : ℝ => (θ * x / (1 + θ ^ 2), θ * x)) (by fun_prop)
    ((gaussianReal 0 (1 / (1 + θ ^ 2) : ℝ).toNNReal).prod (gaussianReal 0 1))

theorem gaussian_ar_exam_three_point_kernel_apply (θ x : ℝ) :
    gaussianARExamThreePointKernel θ x =
      (gaussianReal (θ*x/(1+θ^2)) (1/(1+θ^2) : ℝ).toNNReal).prod
        (gaussianReal (θ*x) 1) := by
  rw [gaussianARExamThreePointKernel, regressionShiftKernel_apply]
  change Measure.map (Prod.map (θ*x/(1+θ^2) + ·) (θ*x + ·)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]

theorem gaussian_ar_exam_three_point_conditional_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    condDistrib (fun ω => (X 0 ω, X 2 ω)) (X 1) P =ᵐ[P.map (X 1)]
      gaussianARExamThreePointKernel θ := by
  intro X
  have hx (n : ℕ) : Measurable (X n) := by
    induction n with
    | zero => exact hm 0
    | succ n ih => exact (measurable_const.mul ih).add (hm _)
  filter_upwards [gaussianAR_three_point_conditional_law P θ X ε hx hi hl
    Filter.EventuallyEq.rfl (fun _ => Filter.Eventually.of_forall fun _ => rfl)] with x h
  exact h.trans (gaussian_ar_exam_three_point_kernel_apply θ x).symm

/-- The printed affine pair really has an unconditional product law. -/
theorem gaussian_ar_exam_unconditional_substitution_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ x : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    HasLaw (fun ω => (θ⁻¹*(x-ε 1 ω), θ*x+ε 2 ω))
      ((gaussianReal (θ⁻¹*x) (NNReal.mk (θ⁻¹^2) (sq_nonneg _))).prod (gaussianReal (θ*x) 1)) P := by
  let f := fun z : ℝ => θ⁻¹ * (x-z)
  let g := fun z : ℝ => θ*x+z
  have h1 : HasLaw (f ∘ ε 1) (gaussianReal (θ⁻¹*x) (NNReal.mk (θ⁻¹^2) (sq_nonneg _))) P := by
    refine ⟨(show Measurable (f ∘ ε 1) by dsimp [f]; fun_prop).aemeasurable, ?_⟩
    rw [← Measure.map_map (by dsimp [f]; fun_prop) (hm 1), (hl 1).map_eq]
    change (gaussianReal 0 1).map ((θ⁻¹ * ·) ∘ (x - ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_sub,
      gaussianReal_map_const_mul, sub_zero, mul_one]
  have h2 : HasLaw (g ∘ ε 2) (gaussianReal (θ*x) 1) P := by
    refine ⟨(show Measurable (g ∘ ε 2) by dsimp [g]; fun_prop).aemeasurable, ?_⟩
    rw [← Measure.map_map (by dsimp [g]; fun_prop) (hm 2), (hl 2).map_eq]
    simp [g, gaussianReal_map_const_add]
  exact ((hi.indepFun (by decide : (1 : ℕ) ≠ 2)).comp
    (show Measurable f by dsimp [f]; fun_prop)
    (show Measurable g by dsimp [g]; fun_prop)).hasLaw_prod h1 h2

/-- The first-coordinate variances disagree for every nonzero parameter
and every conditioning value. -/
theorem gaussian_ar_exam_unconditional_substitution_ne {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ x : ℝ) (hθ : θ ≠ 0)
    (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    P.map (fun ω => (θ⁻¹*(x-ε 1 ω), θ*x+ε 2 ω)) ≠ gaussianARExamThreePointKernel θ x := by
  rw [(gaussian_ar_exam_unconditional_substitution_law P θ x ε hm hi hl).map_eq,
    gaussian_ar_exam_three_point_kernel_apply]
  intro h
  have hf := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map Prod.fst) h
  simp only [Measure.map_fst_prod, measure_univ, one_smul] at hf
  have hv := congrArg (fun ν : Measure ℝ => Var[id; ν]) hf
  simp only [variance_id_gaussianReal] at hv
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (1 + θ ^ 2))] at hv
  change θ⁻¹ ^ 2 = 1 / (1 + θ ^ 2) at hv
  field_simp [hθ, show 1+θ^2 ≠ 0 by positivity] at hv
  linarith

/-- Inside the canonical iid model, at θ=1 the displayed substitution
fails almost everywhere for the actual original-space conditional law. -/
theorem gaussian_ar_exam_three_point_counterexample :
    let P := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    let ε (k : ℕ) (ω : ℕ → ℝ) := ω k
    let X := gaussianARFromInnovations 1 ε
    ∀ᵐ x ∂P.map (X 1), condDistrib (fun ω => (X 0 ω, X 2 ω)) (X 1) P x ≠
      P.map (fun ω => (x-ε 1 ω,x+ε 2 ω)) := by
  intro P ε X
  have hm (k : ℕ) : Measurable (ε k) := measurable_pi_apply k
  have hi : iIndepFun ε P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hl (k : ℕ) : HasLaw (ε k) (gaussianReal 0 1) P :=
    ⟨(hm k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  filter_upwards [gaussian_ar_exam_three_point_conditional_version P 1 ε hm hi hl] with x hx
  rw [hx]
  simpa only [inv_one,one_mul] using
    (gaussian_ar_exam_unconditional_substitution_ne P 1 x one_ne_zero ε hm hi hl).symm

theorem gaussian_ar_exam_three_point_zero {Ω : Type*} (ε : ℕ → Ω → ℝ) :
    gaussianARFromInnovations 0 ε = ε ∧
      ∀ x, gaussianARExamThreePointKernel 0 x = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  constructor
  · funext n ω
    cases n <;> simp [gaussianARFromInnovations]
  · intro x
    simp [gaussian_ar_exam_three_point_kernel_apply]

/-- In each realization the finite bidiagonal transform returns the actual
innovations. Their joint law gives the observation law and its precision. -/
theorem gaussian_ar_exam_bidiagonal_prefix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    let X := gaussianARFromInnovations θ ε
    let T := gaussianARInnovationMatrix θ n
    let Y := fun ω => WithLp.toLp 2 (fun i : Fin (n+1) => X i.val ω)
    (∀ i j, T i j = (if j = i then 1 else 0) - (if j.val+1 = i.val then θ else 0)) ∧
      T.IsLowerTriangular ∧ T.det = 1 ∧
      (∀ ω, (fun i : Fin (n+1) => ε i.val ω) = T *ᵥ (fun j => X j.val ω)) ∧
      HasLaw (fun ω => WithLp.toLp 2 (fun i : Fin (n+1) => ε i.val ω)) (multivariateGaussian 0 1) P ∧
      HasLaw Y (multivariateGaussian 0 (T.transpose * T)⁻¹) P ∧
      (gaussianCovarianceMatrix (P.map Y))⁻¹ = T.transpose * T := by
  intro X T Y
  have ht := gaussianARInnovationMatrix_triangular_det θ n
  exact ⟨fun _ _ => rfl,ht.1,ht.2,
    fun ω => gaussianAR_innovations_eq_matrix_mulVec θ (fun k => X k ω)
      (fun k => ε k ω) rfl (fun _ => rfl) n,
    (gaussian_ar_exam_prefix_standard_laws P ε hi hl n).1,
    gaussianAR_observation_law_and_precision P θ X ε hi hl Filter.EventuallyEq.rfl
      (fun _ => Filter.Eventually.of_forall fun _ => rfl) n⟩

end ProSto.Gaussian
