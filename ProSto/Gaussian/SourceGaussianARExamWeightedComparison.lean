import ProSto.Gaussian.SourceGaussianARInnovationRecursion
import ProSto.Gaussian.ConditionalRegressionKernel
import Mathlib.Probability.ProductMeasure

/-! Scalar marginals, first-pair conditional laws, and equality of the
actual AR(1) and weighted-series path laws in the 2025–2026 midterm. -/
open MeasureTheory ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

def gaussianARExamWeighted {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range (n+1), θ^j * ε j ω

/-- Forward and reversed iid prefixes both have the standard Gaussian
product law. Their weighted projections are the two printed scalar laws. -/
theorem gaussian_ar_exam_reversed_marginals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    let Q := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
    HasLaw (fun ω (i : Fin (n+1)) => ε i.val ω) Q P ∧
    HasLaw (fun ω (i : Fin (n+1)) => ε i.rev.val ω) Q P ∧
    (∀ ω, gaussianARFromInnovations θ ε n ω =
      ∑ j ∈ Finset.range (n+1), θ^j * ε (n-j) ω) ∧
    P.map (gaussianARFromInnovations θ ε n) = P.map (gaussianARExamWeighted θ ε n) := by
  intro Q
  have h (g : Fin (n+1) → ℕ) (hg : Function.Injective g) :
      HasLaw (fun ω i => ε (g i) ω) Q P := by
    refine ⟨AEMeasurable.of_eval (fun i => (hl _).aemeasurable), ?_⟩
    rw [(hi.precomp hg).map_fun_eq_pi_map (fun i => (hl (g i)).aemeasurable)]
    exact congrArg Measure.pi (funext fun i => (hl (g i)).map_eq)
  have hf := h (fun i => i.val) Fin.val_injective
  have hr := h (fun i => i.rev.val) (Fin.val_injective.comp Fin.rev_injective)
  let S := fun z : Fin (n+1) → ℝ => ∑ i, θ^i.val * z i
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hexp := (source_gaussian_ar_innovation_recursion P θ ε hi hl).2.2.1
  have hrev (ω : Ω) : gaussianARFromInnovations θ ε n ω =
      ∑ j ∈ Finset.range (n+1), θ^j * ε (n-j) ω := by
    rw [hexp, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hr' := Equiv.sum_comp (Fin.revPerm (n := n+1))
      (fun i : Fin (n+1) => θ^i.val * ε (n-i.val) ω)
    rw [← hr']
    apply Finset.sum_congr rfl
    intro i _
    have hv : (Fin.revPerm i).val = n-i.val := by simp [Fin.revPerm, Fin.val_rev]
    rw [hv, Nat.sub_sub_self (by omega : i.val ≤ n)]
  have eqX : gaussianARFromInnovations θ ε n = S ∘ (fun ω (i : Fin (n+1)) => ε i.rev.val ω) := by
    funext ω
    rw [hrev, ← Fin.sum_univ_eq_sum_range]
    simp [S, Fin.val_rev]
  have eqY : gaussianARExamWeighted θ ε n = S ∘ (fun ω (i : Fin (n+1)) => ε i.val ω) := by
    funext ω
    exact (Fin.sum_univ_eq_sum_range (fun j => θ^j * ε j ω) (n+1)).symm
  refine ⟨hf, hr, hrev, ?_⟩
  rw [eqX, eqY, ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hr.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hf.aemeasurable, hf.map_eq, hr.map_eq]

/-- Both coordinate orders have the printed Euclidean N(0,I) law. -/
theorem gaussian_ar_exam_prefix_standard_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    HasLaw (fun ω => WithLp.toLp 2 (fun i : Fin (n+1) => ε i.val ω))
      (multivariateGaussian 0 1) P ∧
    HasLaw (fun ω => WithLp.toLp 2 (fun i : Fin (n+1) => ε i.rev.val ω))
      (multivariateGaussian 0 1) P := by
  have hs := gaussian_ar_exam_reversed_marginals P 0 ε hi hl n
  have ht : HasLaw (WithLp.toLp 2 : (Fin (n+1) → ℝ) → EuclideanSpace ℝ (Fin (n+1)))
      (stdGaussian _) (Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  rw [multivariateGaussian_zero_one]
  exact ⟨ht.comp hs.1, ht.comp hs.2.1⟩

/-- Conditional laws of the first responses given the common initial
innovation. These Gaussian versions are defined at every real x, including
θ=0, when the weighted series has deterministic response. -/
theorem gaussian_ar_exam_first_conditional_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    (condDistrib (gaussianARFromInnovations θ ε 1) (ε 0) P =ᵐ[P.map (ε 0)]
      fun x => gaussianReal (θ*x) 1) ∧
    (condDistrib (gaussianARExamWeighted θ ε 1) (ε 0) P =ᵐ[P.map (ε 0)]
      fun x => gaussianReal x ⟨θ^2, sq_nonneg _⟩) := by
  have h01 := hi.indepFun (by decide : (0:ℕ) ≠ 1)
  have hX := condDistrib_eq_shiftKernel_of_independent_residual (ε 0) (ε 1)
    (gaussianARFromInnovations θ ε 1) (hm 0) (hm 1) ((measurable_const.mul (hm 0)).add (hm 1))
    (fun x => θ*x) (by fun_prop) h01 (fun _ => rfl)
  let R := fun ω => θ * ε 1 ω
  have hR : Measurable R := measurable_const.mul (hm 1)
  have hY (ω : Ω) : gaussianARExamWeighted θ ε 1 ω = ε 0 ω + R ω := by
    simp [gaussianARExamWeighted, Finset.sum_range_succ,R]
  have hnew : IndepFun (ε 0) R P := h01.comp measurable_id (by fun_prop : Measurable (fun r : ℝ => θ*r))
  have hT := condDistrib_eq_shiftKernel_of_independent_residual (ε 0) R
    (gaussianARExamWeighted θ ε 1) (hm 0) hR ((funext hY) ▸ (hm 0).add hR)
    id measurable_id hnew hY
  have hRL : P.map R = gaussianReal 0 ⟨θ^2, sq_nonneg _⟩ := by
    change P.map ((fun r : ℝ => θ*r) ∘ ε 1) = _
    rw [← Measure.map_map (by fun_prop) (hm _), (hl 1).map_eq, gaussianReal_map_const_mul]
    simp
    rfl
  constructor
  · filter_upwards [hX] with x hx
    rw [hx, regressionShiftKernel_apply, (hl 1).map_eq, gaussianReal_map_const_add, zero_add]
  · filter_upwards [hT] with x hx
    rw [hx, regressionShiftKernel_apply, hRL]
    simp only [id_eq, gaussianReal_map_const_add, zero_add]

/-- At θ=1 both processes are the same function of each sample path. -/
theorem gaussian_ar_exam_weighted_at_one {Ω : Type*} (ε : ℕ → Ω → ℝ) :
    gaussianARFromInnovations 1 ε = gaussianARExamWeighted 1 ε := by
  funext n ω
  induction n with
  | zero => simp [gaussianARFromInnovations, gaussianARExamWeighted]
  | succ n ih =>
    change 1 * gaussianARFromInnovations 1 ε n ω + ε (n+1) ω = _
    rw [ih]
    simp [gaussianARExamWeighted, Finset.sum_range_succ]

/-- The first two coordinates already distinguish the two laws for every
θ ≠ 1. Thus the full path-law assertion has exactly the same exception. -/
theorem gaussian_ar_exam_pair_and_path_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let Y := gaussianARExamWeighted θ ε
    (P.map (fun ω => (X 0 ω, X 1 ω)) = P.map (fun ω => (Y 0 ω, Y 1 ω)) ↔ θ = 1) ∧
    (P.map (fun ω n => X n ω) = P.map (fun ω n => Y n ω) ↔ θ = 1) := by
  intro X Y
  have h0 : Y 0 = ε 0 := by
    funext ω
    simp [Y, gaussianARExamWeighted]
  have pairImp (h : P.map (fun ω => (X 0 ω, X 1 ω)) = P.map (fun ω => (Y 0 ω, Y 1 ω))) :
      θ = 1 := by
    have hpair : P.map (fun ω => (ε 0 ω, X 1 ω)) = P.map (fun ω => (ε 0 ω, Y 1 ω)) := by
      rw [show X 0 = ε 0 from rfl, h0] at h
      exact h
    have hk : condDistrib (X 1) (ε 0) P = condDistrib (Y 1) (ε 0) P := by
      rw [condDistrib, condDistrib]
      congr 1
    obtain ⟨hX,hY⟩ := gaussian_ar_exam_first_conditional_laws P θ ε hm hi hl
    change condDistrib (X 1) (ε 0) P =ᵐ[P.map (ε 0)] _ at hX
    change condDistrib (Y 1) (ε 0) P =ᵐ[P.map (ε 0)] _ at hY
    rw [hk] at hX
    have he := hX.symm.trans hY
    rw [(hl 0).map_eq] at he
    let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
    obtain ⟨x, heq, hx⟩ := (he.and ((gaussianReal 0 1).ae_ne 0)).exists
    have havg := congrArg (fun ν : Measure ℝ => ∫ z, id z ∂ν) heq
    change (∫ z, z ∂gaussianReal (θ*x) 1) = (∫ z, z ∂gaussianReal x ⟨θ^2, sq_nonneg _⟩) at havg
    rw [integral_id_gaussianReal, integral_id_gaussianReal] at havg
    apply (mul_left_inj' hx).mp
    simpa using havg
  have hXm (k : ℕ) : Measurable (X k) := by
    induction k with
    | zero => exact hm 0
    | succ k ih => exact (measurable_const.mul ih).add (hm _)
  have hYm (k : ℕ) : Measurable (Y k) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (hm i))
  have mproj : Measurable (fun z : ℕ → ℝ => (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  constructor
  · refine ⟨pairImp, ?_⟩
    rintro rfl
    simp [X, Y, gaussian_ar_exam_weighted_at_one]
  · constructor
    · intro h
      apply pairImp
      have h' := congrArg (fun ν : Measure (ℕ → ℝ) => ν.map (fun z => (z 0, z 1))) h
      exact (Measure.map_map mproj (measurable_pi_iff.mpr hXm)).symm.trans
        (h'.trans (Measure.map_map mproj (measurable_pi_iff.mpr hYm)))
    · rintro rfl
      simp [X, Y, gaussian_ar_exam_weighted_at_one]

/-- Even when the two path laws differ, particular two-coordinate marginals
can agree. At θ=-1 the observations at times zero and two coincide pathwise. -/
theorem gaussian_ar_exam_equal_nonconsecutive_pair {Ω : Type*} (ε : ℕ → Ω → ℝ) :
    (fun ω => (gaussianARFromInnovations (-1) ε 0 ω, gaussianARFromInnovations (-1) ε 2 ω)) =
    (fun ω => (gaussianARExamWeighted (-1) ε 0 ω, gaussianARExamWeighted (-1) ε 2 ω)) := by
  funext ω
  apply Prod.ext
  · simp [gaussianARFromInnovations, gaussianARExamWeighted]
  · simp [gaussianARFromInnovations, gaussianARExamWeighted, Finset.sum_range_succ]
    <;> ring

/-- Uniqueness of the path law from every finite collection of coordinates,
as invoked at the end of the exam solution. -/
theorem gaussian_ar_exam_path_law_iff_finite_marginals (P Q : Measure (ℕ → ℝ))
    [IsFiniteMeasure P] : P = Q ↔ ∀ I : Finset ℕ, P.map I.restrict = Q.map I.restrict := by
  constructor
  · rintro rfl I
    rfl
  · intro h
    exact IsProjectiveLimit.unique (P := fun I : Finset ℕ => P.map I.restrict)
      (fun _ => rfl) (fun I => (h I).symm)

/-- A concrete model for the exception to the printed unconditional
inequality of path laws. Its innovations are an iid standard-normal sequence. -/
theorem gaussian_ar_exam_weighted_canonical_counterexample :
    let P := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    let ε (n : ℕ) (ω : ℕ → ℝ) := ω n
    iIndepFun ε P ∧ (∀ n, HasLaw (ε n) (gaussianReal 0 1) P) ∧
    P.map (fun ω n => gaussianARFromInnovations 1 ε n ω) =
      P.map (fun ω n => gaussianARExamWeighted 1 ε n ω) := by
  intro P ε
  refine ⟨iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id), ?_, ?_⟩
  · intro n
    exact ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  · rw [gaussian_ar_exam_weighted_at_one]

end ProSto.Gaussian
