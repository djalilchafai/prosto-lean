import ProSto.Markov.ReversibilitySourceJointMeasure
import ProSto.Markov.ReversibilitySourceFiniteTruncation

/-! Source `revfonc`: the complex L2 pairing identity. Absolute
integrability is derived on the actual π measure before using Fubini. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceComplexL2Pairing (μ : Measure E) (f g : E → ℂ) : ℂ :=
  ∫ x, f x * star (g x) ∂μ

theorem sourceDetailedBalance_l2_pairing (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K)
    (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    sourceComplexL2Pairing μ (sourceComplexKernelAverage K f) g =
      sourceComplexL2Pairing μ f (sourceComplexKernelAverage K g) := by
  let π := sourceReversibleJointMeasure μ K hK
  let H : E × E → ℂ := fun z => f z.2 * star (g z.1)
  have hH : Integrable H π := sourceReversibleJointMeasure_pairing_integrable μ K hK hb f g hf hg
  have hs : MeasurePreserving Prod.swap π π := sourceReversibleJointMeasure_swap μ K hK hb
  have hHs : Integrable (H ∘ Prod.swap) π := hs.integrable_comp_of_integrable hH
  have hswap : (∫ z, H (Prod.swap z) ∂π) = ∫ z, H z ∂π :=
    sourceReversible_integral_swap_by_finite_support π hs H hH
  have hleft : (∫ z, H z ∂π) = sourceComplexL2Pairing μ (sourceComplexKernelAverage K f) g := by
    change (∫ z, H z ∂(μ ⊗ₘ sourceRowKernel K hK)) = _
    rw [Measure.integral_compProd hH]
    simp only [H, integral_mul_const]
    rfl
  have hright : (∫ z, H (Prod.swap z) ∂π) =
      sourceComplexL2Pairing μ f (sourceComplexKernelAverage K g) := by
    change (∫ z, (H ∘ Prod.swap) z ∂(μ ⊗ₘ sourceRowKernel K hK)) = _
    rw [Measure.integral_compProd hHs]
    simp only [Function.comp_def, H, Prod.swap, integral_const_mul]
    change (∫ x, f x * (∫ y, (starRingEnd ℂ) (g y) ∂sourceKernelRowMeasure K x) ∂μ) = _
    simp_rw [integral_conj]
    rfl
  exact hleft.symm.trans (hswap.symm.trans hright)

end ProSto.Markov
