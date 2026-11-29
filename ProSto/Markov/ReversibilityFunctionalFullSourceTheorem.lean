import ProSto.Markov.ReversibilitySourceSelfAdjoint

/-! Full `revfonc`, ch-markov.tex3014–3076: detailed balance, the actual
countable matrix identity DP=PᵀD, and a self-adjoint complex L2 operator are
equivalent. The measure is only finite at each singleton, as stipulated in
the chapter; neither finite total mass nor full support is required. -/
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Literal functional condition, with an actual bounded operator on the
Hilbert quotient, identified on every original representative. -/
def SourceComplexL2SelfAdjointCondition (μ : Measure E) (K : E → E → ℝ≥0∞) : Prop :=
  (∀ f : E → ℂ, MemLp f 2 μ → MemLp (sourceComplexKernelAverage K f) 2 μ) ∧
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      IsSelfAdjoint T ∧ ∀ (f : E → ℂ) (hf : MemLp f 2 μ),
        (T (hf.toLp f) : E → ℂ) =ᵐ[μ] sourceComplexKernelAverage K f

theorem revfonc_full_source_theorem [DecidableEq E]
    (μ : Measure E) (hμ : ∀ x, μ {x} ≠ ∞)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    (SourceDetailedBalance (fun x => μ {x}) K ↔
      sourceCountableMatrixProduct (Matrix.diagonal (fun x => μ {x})) K =
        sourceCountableMatrixProduct (Matrix.transpose K) (Matrix.diagonal (fun x => μ {x}))) ∧
    (SourceDetailedBalance (fun x => μ {x}) K ↔ SourceComplexL2SelfAdjointCondition μ K) := by
  haveI : SigmaFinite μ := Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr
    (fun x => lt_top_iff_ne_top.mpr (hμ x))
  refine ⟨sourceDetailedBalance_iff_matrix_identity _ _, ?_⟩
  constructor
  · intro hb
    refine ⟨?_, sourceComplexL2Operator μ K hK hb,
      sourceComplexL2Operator_selfAdjoint μ K hK hb,
      sourceComplexL2Operator_original_representative μ K hK hb⟩
    intro f hf
    exact (sourceComplexKernelAverage_memLp μ K hK
      (sourceDetailedBalance_measure_invariant μ K hK hb) f hf).1
  · rintro ⟨_, T, hT, hTf⟩
    exact sourceDetailedBalance_of_selfAdjoint_operator μ hμ K hK T hT hTf

/-- The quotient operator is the actual countable matrix action on a
set of rows with null complement, including when the invariant total mass is infinite. -/
theorem sourceComplexKernelAverage_eq_tsum_ae (μ : Measure E)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) (f : E → ℂ) (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, sourceComplexKernelAverage K f x = ∑' y, (K x y).toReal • f y := by
  filter_upwards [sourceInvariant_memLp_rows_ae μ K
    (sourceDetailedBalance_measure_invariant μ K hK hb) f hf] with x hfx
  haveI := sourceKernelRowMeasure_probability K hK x
  simpa only [sourceComplexKernelAverage, Measure.real, sourceKernelRowMeasure_singleton] using
    integral_countable (hfx.integrable (by norm_num))

end ProSto.Markov
