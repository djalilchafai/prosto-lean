import ProSto.Brownian.BmFourierLaplaceSourceEventTests
import ProSto.Brownian.BmFourierLaplaceVectorUniqueness

/-! Reverse Fourier tests for arbitrary vector increments, including raw
null past events. The test family determines the full vector distribution. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_conditional_fourier_restricted_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D) (v : ℝ≥0)
    (hCE : ∀ freq : Fin d → ℝ,
      P[(fun ω => Complex.exp ((sourceBrownianDot freq (D ω) : ℂ)*Complex.I)) | m] =ᵐ[P]
        fun _ => Complex.exp (-(((v : ℝ)*sourceBrownianFrequencySquare freq/2 : ℝ) : ℂ)))
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    letI : MeasurableSpace Ω := mΩ
    (P.restrict A).map D=P A • sourceBrownianGaussian d v := by
  letI : MeasurableSpace Ω := mΩ
  haveI : IsFiniteMeasure (P A • sourceBrownianGaussian d v) :=
    Measure.smul_finite _ (measure_ne_top P A)
  apply Measure.ext_of_charFunDual
  funext L
  let freq : Fin d → ℝ := fun i => L (Pi.single i 1)
  have hf : sourceBrownianDot freq = L := funext (sourceBrownianDot_dual L)
  have hint : Integrable (fun ω => Complex.exp ((sourceBrownianDot freq (D ω) : ℂ)*Complex.I)) P := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · have hg : Measurable (fun x : Fin d → ℝ => Complex.exp ((sourceBrownianDot freq x : ℂ)*Complex.I)) := by
        unfold sourceBrownianDot
        fun_prop
      exact (hg.comp hD).aestronglyMeasurable
    · filter_upwards with ω
      simp [Complex.norm_exp]
  have hset := source_conditional_constant_setIntegral P m hm _ hint _ (hCE freq) A hA
  have hgauss := sourceBrownianGaussian_fourier_integral freq v
  rw [hf] at hset hgauss
  rw [charFunDual_apply, charFunDual_apply, integral_map hD.aemeasurable (by fun_prop),
    integral_smul_measure]
  change (∫ ω in A, Complex.exp ((L (D ω) : ℂ)*Complex.I) ∂P) = _
  rw [hgauss]
  exact hset

theorem source_conditional_fourier_law_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D) (v : ℝ≥0)
    (hCE : ∀ freq : Fin d → ℝ,
      P[(fun ω => Complex.exp ((sourceBrownianDot freq (D ω) : ℂ)*Complex.I)) | m] =ᵐ[P]
        fun _ => Complex.exp (-(((v : ℝ)*sourceBrownianFrequencySquare freq/2 : ℝ) : ℂ))) :
    letI : MeasurableSpace Ω := mΩ
    HasLaw D (sourceBrownianGaussian d v) P ∧ Indep (MeasurableSpace.comap D inferInstance) m P := by
  letI : MeasurableSpace Ω := mΩ
  exact source_law_independent_of_restricted_images P m D hD _
    (source_conditional_fourier_restricted_law P m hm D hD v hCE)

end ProSto.Brownian
