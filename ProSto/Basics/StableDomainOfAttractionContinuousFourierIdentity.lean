import ProSto.Basics.StableDomainOfAttractionContinuousCentering
import ProSto.Basics.StableLevyContinuousCharacteristicKernel
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Exact continuous-compensation Fourier identities for the actual
original law and its rescaled jump measures. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_continuous_fourier_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    (∫ x, stableLevyContinuousCharacteristicKernel t x ∂μ) = charFun μ t-1-
      ((t : ℂ)*Complex.I)*((∫ x, stableLevyContinuousTruncation x ∂μ) : ℂ) := by
  let f : ℝ → ℂ := fun x => Complex.exp ((t*x : ℝ)*Complex.I)
  let g : ℝ → ℂ := fun x => ((t : ℂ)*Complex.I)*(stableLevyContinuousTruncation x : ℂ)
  have hf : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [] with x
    simp [f,Complex.norm_exp]
  have hc : Integrable stableLevyContinuousTruncation μ := by
    apply (integrable_const (1 : ℝ)).mono' stableLevyContinuousTruncation_continuous.aestronglyMeasurable
    exact Eventually.of_forall stableLevyContinuousTruncation_abs_le_one
  have hg : Integrable g μ := hc.ofReal.const_mul _
  have he : stableLevyContinuousCharacteristicKernel t = fun x => f x-1-g x := by
    funext x
    dsimp [stableLevyContinuousCharacteristicKernel,f,g]
    push_cast
    ring
  have hchar : (∫ x, f x ∂μ) = charFun μ t := by rw [charFun_apply]; congr 1
  rw [he,integral_sub (f := fun x => f x-1) (g := g) (hf.sub (integrable_const 1)) hg,
    integral_sub (f := f) (g := fun _ : ℝ => (1 : ℂ)) hf (integrable_const 1),
    hchar,integral_const,probReal_univ,one_smul]
  change _-(∫ x, ((t : ℂ)*Complex.I)*(stableLevyContinuousTruncation x : ℂ) ∂μ) = _
  rw [integral_const_mul,integral_complex_ofReal]

theorem stableDomain_scaled_continuous_fourier_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableDomainScaledJumpMeasure μ a n) =
      (n : ℂ)*(charFun μ (t/a n)-1-
        ((t*stableDomainContinuousCenteringMean μ a n : ℝ) : ℂ)*Complex.I) := by
  have hscalar : n • μ.map (fun x => x/a n) = (n : ℝ≥0∞) • μ.map (fun x => x/a n) := by
    ext s hs
    simp only [Measure.smul_apply,nsmul_eq_mul,smul_eq_mul]
  rw [stableDomainScaledJumpMeasure,hscalar,integral_smul_measure,ENNReal.toReal_natCast,
    Complex.real_smul,stableDomain_continuous_fourier_identity]
  have he : (fun x : ℝ => x/a n) = fun x => (a n)⁻¹*x := by funext x; ring
  have hchar : charFun (μ.map (fun x : ℝ => x/a n)) t = charFun μ (t/a n) := by
    rw [he,charFun_map_mul]
    congr 1
    ring
  rw [hchar,integral_map (f := fun x : ℝ => (stableLevyContinuousTruncation x : ℂ))
    (by fun_prop : Measurable (fun x : ℝ => x/a n)).aemeasurable
    (Complex.continuous_ofReal.comp stableLevyContinuousTruncation_continuous).aestronglyMeasurable,
    integral_complex_ofReal]
  unfold stableDomainContinuousCenteringMean
  push_cast
  ring

end ProSto.Basics
