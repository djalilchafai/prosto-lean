import ProSto.Brownian.BmSourceExistenceSubcritical
import ProSto.Gaussian.GaussianExerciseMomentsScalar
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Independent scalar Brownian copies and the exactly normalized even
increment moment used in the proof of the Brownian existence corollary. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The actual d-coordinate model consists of mutually independent copies
of the original scalar Brownian trajectory with its full product-space law. -/
theorem source_brownian_vector_independent_trajectory_copies (d : ℕ) :
    let P := brownianSourceVectorProbability d
    let B := brownianSourceVectorModel d
    let traj := fun (i : Fin d) (ω : BrownianSourceVectorSample d) (t : ℝ≥0) => B t ω i
    IsSourceFilteredBrownian d P (brownianSourceVectorFiltration d) B ∧
      (∀ i : Fin d, IsBrownianReal (fun t ω => B t ω i) P) ∧
      iIndepFun traj P ∧
      ∀ i : Fin d, HasLaw (traj i) (preBrownianNormalProduct.map (fun ω t => brownianSourceScalarModel t ω)) P := by
  let path (ω : PreBrownianNormalSample) (t : ℝ≥0) := brownianSourceScalarModel t ω
  have hm : Measurable path := Measurable.of_eval brownianSourceScalarModel_measurable
  have hP (i : Fin d) := (measurePreserving_eval (fun _ : Fin d => preBrownianNormalProduct) i).hasLaw
  refine ⟨brownian_source_vector_model d,fun i => ?_,iIndepFun_pi (fun _ => hm.aemeasurable), fun i => ?_⟩
  · refine ⟨⟨fun I => ?_⟩,ae_of_all _ (fun ω => ?_)⟩
    · exact (brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.hasLaw I).comp (hP i)
    · exact brownianSourceScalarModel_modification.continuous (ω i)
  · exact (show HasLaw path (preBrownianNormalProduct.map path) preBrownianNormalProduct from
      ⟨hm.aemeasurable,rfl⟩).comp (hP i)

/-- The footnote's factorial quotient includes the zeroth moment. -/
theorem brownian_standard_even_moment_factorial (n : ℕ) :
    (∫ x : ℝ, x^(2*n) ∂gaussianReal 0 1) = (Nat.factorial (2*n):ℝ) / (2^n * (n.factorial:ℝ)) := by
  rw [ProSto.Gaussian.wick_gaussianReal_even_moment]
  simp only [NNReal.coe_one,one_pow,mul_one]
  apply (eq_div_iff (by positivity)).mpr
  have h : (2*n).factorial = (2^n*n.factorial)*Nat.doubleFactorial (2*n-1) := by
    cases n with
    | zero => simp
    | succ n =>
      have he : 2*(n+1)-1+1 = 2*(n+1) := by omega
      have hh := Nat.factorial_eq_mul_doubleFactorial (2*(n+1)-1)
      rwa [he,Nat.doubleFactorial_two_mul] at hh
  have h' : ((2*n).factorial:ℝ) = ((2:ℝ)^n*(n.factorial:ℝ))*Nat.doubleFactorial (2*n-1) := by
    exact_mod_cast h
  rw [h',mul_comm]

/-- Every standardized nonzero-time increment has standard normal law.
Its actual even moments equal the source coefficient times (t−s)ⁿ. -/
theorem brownian_standardized_increment_even_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (hst : s < t) :
    HasLaw (fun ω => (B t ω-B s ω)/Real.sqrt ((t:ℝ)-s)) (gaussianReal 0 1) P ∧
    ∀ n : ℕ, Integrable (fun ω => (B t ω-B s ω)^(2*n)) P ∧
      (∫ ω, (B t ω-B s ω)^(2*n) ∂P) =
        (∫ z : ℝ, z^(2*n) ∂gaussianReal 0 1)*((t:ℝ)-s)^n ∧
      (∫ z : ℝ, z^(2*n) ∂gaussianReal 0 1) = (Nat.factorial (2*n):ℝ) / (2^n * (n.factorial:ℝ)) := by
  have hv : (0:ℝ) < (t:ℝ)-s := sub_pos.mpr hst
  have hv' : (nndist (t:ℝ) (s:ℝ):ℝ) = (t:ℝ)-s := by
    rw [coe_nndist,Real.dist_eq,abs_of_nonneg hv.le]
  have hl := hB.hasLaw_sub t s
  constructor
  · have he := gaussianReal_div_const hl (Real.sqrt ((t:ℝ)-s))
    convert he using 1
    · congr 1
      · simp
      · apply NNReal.eq
        change (1:ℝ) = (nndist (t:ℝ) (s:ℝ):ℝ) / (Real.sqrt ((t:ℝ)-s))^2
        rw [hv',Real.sq_sqrt hv.le,div_self hv.ne']
  · intro n
    have hι := ProSto.Gaussian.gaussianExerciseMoments_integrable 0 (nndist (t:ℝ) (s:ℝ)) (2*n)
    refine ⟨hl.integrable_comp hι,?_,brownian_standard_even_moment_factorial n⟩
    · have hE := hl.integral_comp hι.aestronglyMeasurable
      change (∫ ω, (B t ω-B s ω)^(2*n) ∂P) = ∫ x : ℝ, x^(2*n) ∂gaussianReal 0 (nndist (t:ℝ) (s:ℝ)) at hE
      rw [hE]
      rw [ProSto.Gaussian.wick_gaussianReal_even_moment,ProSto.Gaussian.wick_gaussianReal_even_moment,hv']
      simp

end ProSto.Brownian
