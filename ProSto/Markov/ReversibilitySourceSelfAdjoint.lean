import ProSto.Markov.ReversibilitySourceL2Operator
import ProSto.Markov.ReversibilitySourceL2Atoms

/-! Actual complex Hilbert-space self-adjointness, including identification
of the operator on every original L2 representative. -/
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceComplexL2Pairing_of_coe (μ : Measure E)
    (F G : Lp ℂ 2 μ) (f g : E → ℂ)
    (hF : (F : E → ℂ) =ᵐ[μ] f) (hG : (G : E → ℂ) =ᵐ[μ] g) :
    sourceComplexL2Pairing μ f g = inner ℂ G F := by
  rw [L2.inner_def]
  unfold sourceComplexL2Pairing
  apply integral_congr_ae
  filter_upwards [hF, hG] with x hFx hGx
  simp only [RCLike.inner_apply, starRingEnd_apply, hFx, hGx]

theorem sourceComplexL2Operator_selfAdjoint (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) :
    IsSelfAdjoint (sourceComplexL2Operator μ K hK hb) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  have hTf : (sourceComplexL2Operator μ K hK hb f : E → ℂ) =ᵐ[μ]
      sourceComplexKernelAverage K f := sourceComplexL2Action_coe μ K hK hb f
  have hTg : (sourceComplexL2Operator μ K hK hb g : E → ℂ) =ᵐ[μ]
      sourceComplexKernelAverage K g := sourceComplexL2Action_coe μ K hK hb g
  have hl := sourceComplexL2Pairing_of_coe μ g (sourceComplexL2Operator μ K hK hb f)
    g (sourceComplexKernelAverage K f) Filter.EventuallyEq.rfl hTf
  have hr := sourceComplexL2Pairing_of_coe μ (sourceComplexL2Operator μ K hK hb g) f
    (sourceComplexKernelAverage K g) f hTg Filter.EventuallyEq.rfl
  exact hl.symm.trans ((sourceDetailedBalance_l2_pairing μ K hK hb g f
    (Lp.memLp g) (Lp.memLp f)).symm.trans hr)

theorem sourceComplexL2Operator_original_representative (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) (f : E → ℂ) (hf : MemLp f 2 μ) :
    (sourceComplexL2Operator μ K hK hb (hf.toLp f) : E → ℂ) =ᵐ[μ]
      sourceComplexKernelAverage K f :=
  (sourceComplexL2Action_coe μ K hK hb (hf.toLp f)).trans
    (sourceComplexKernelAverage_congr_ae μ K hK hb hf.coeFn_toLp)

theorem sourceDetailedBalance_of_selfAdjoint_operator (μ : Measure E)
    (hμ : ∀ x, μ {x} ≠ ∞) (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hT : IsSelfAdjoint T)
    (hTf : ∀ (f : E → ℂ) (hf : MemLp f 2 μ),
      (T (hf.toLp f) : E → ℂ) =ᵐ[μ] sourceComplexKernelAverage K f) :
    SourceDetailedBalance (fun x => μ {x}) K := by
  apply sourceDetailedBalance_of_l2_pairing μ hμ K hK
  intro f g hf hg
  have hl := sourceComplexL2Pairing_of_coe μ (T (hf.toLp f)) (hg.toLp g)
    (sourceComplexKernelAverage K f) g (hTf f hf) hg.coeFn_toLp
  have hr := sourceComplexL2Pairing_of_coe μ (hf.toLp f) (T (hg.toLp g))
    f (sourceComplexKernelAverage K g) hf.coeFn_toLp (hTf g hg)
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) (hg.toLp g) (hf.toLp f)
  exact hl.trans (hs.symm.trans hr.symm)

end ProSto.Markov
