import ProSto.Brownian.WienerIntegralGaussianLaw

/-! The two printed integral expressions in the Wiener isometry, and its
Brownian cross-moment. All expressions use actual L² representatives. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerHilbert_inner_integral (f g : SourceWienerHilbert) :
    inner ℝ f g = ∫ x in Ici (0 : ℝ), f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp [real_inner_comm,mul_comm])

theorem sourceWienerIntegral_product_integral (f g : SourceWienerHilbert) :
    (∫ ω,sourceWienerVariable P B hB f ω * sourceWienerVariable P B hB g ω ∂P) =
      inner ℝ f g := by
  rw [← sourceWienerIntegral_inner P B hB,L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by simp [sourceWienerVariable,real_inner_comm,mul_comm])

theorem sourceWienerHilbert_time_inner (t : ℝ≥0) (f : SourceWienerHilbert) :
    inner ℝ (sourceWienerTimeVector t) f = ∫ x in Ioc (0 : ℝ) t, f x := by
  rw [sourceWienerTimeVector,sourceWienerInterval,L2.inner_indicatorConstLp_one]
  change (∫ x,f x ∂sourceWienerTimeMeasure.restrict (Ioc (0 : ℝ) t)) = _
  have he := sourceWienerTimeMeasure_restrict_Ioc 0 t
  simp only [NNReal.coe_zero] at he
  rw [he]

theorem sourceWienerVariable_Brownian_product (t : ℝ≥0) (f : SourceWienerHilbert) :
    (∫ ω,B t ω * sourceWienerVariable P B hB f ω ∂P) = ∫ x in Ioc (0 : ℝ) t, f x := by
  rw [← sourceWienerHilbert_time_inner]
  have hI := sourceWienerIntegral_product_integral P B hB (sourceWienerTimeVector t) f
  rw [← hI]
  apply integral_congr_ae
  exact ((show sourceWienerVariable P B hB (sourceWienerTimeVector t) =ᵐ[P] B t from
    by change (sourceWienerIntegral P B hB (sourceWienerTimeVector t) : Ω → ℝ) =ᵐ[P] B t
       rw [sourceWienerIntegral_time]
       exact sourceWienerBrownianLp_ae P B hB t).mul (Filter.EventuallyEq.rfl)).symm

end ProSto.Brownian
