import ProSto.Basics.StableLevyCharacteristicKernel
import ProSto.Basics.StableDomainOfAttractionTruncatedCentering
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Exact original-law Fourier identity for canonical truncated centering.
It uses actual integrals, without any attraction-limit premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_compensated_fourier_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    (∫ x, stableLevyCharacteristicKernel t x ∂μ) =
      charFun μ t-1-((t*stableDomainTruncatedMean μ 1 : ℝ) : ℂ)*Complex.I := by
  let f : ℝ → ℂ := fun x => Complex.exp ((t*x : ℝ)*Complex.I)
  let g : ℝ → ℂ := fun x => ((t : ℂ)*Complex.I)*(stableDomainTruncate 1 x : ℂ)
  have hf : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [] with x
    simp [f,Complex.norm_exp]
  have hg : Integrable g μ :=
    (stableDomainTruncate_integrable μ 1 (by norm_num)).ofReal.const_mul _
  have he : stableLevyCharacteristicKernel t = fun x => f x-1-g x := by
    funext x
    dsimp [stableLevyCharacteristicKernel,f,g,stableDomainTruncate]
    split_ifs <;> push_cast <;> ring
  have hc : (∫ x, f x ∂μ) = charFun μ t := by
    rw [charFun_apply]
    congr 1
  rw [he]
  rw [integral_sub (f := fun x => f x-1) (g := g) (hf.sub (integrable_const 1)) hg,
    integral_sub (f := f) (g := fun _ : ℝ => (1 : ℂ)) hf (integrable_const 1),
    hc,integral_const,probReal_univ,one_smul]
  dsimp [g]
  rw [integral_const_mul,integral_complex_ofReal]
  unfold stableDomainTruncatedMean
  push_cast
  ring

end ProSto.Basics
