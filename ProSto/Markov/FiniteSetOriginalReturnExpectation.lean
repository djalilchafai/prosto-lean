import ProSto.Markov.FiniteSetExcursionExpectationBound

/-! `critrecpos`: positive Tonelli sums the derived excursion bounds and
transports finite expected return from the actual observed finite trace back
to the actual original first positive return. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem actualFiniteSetTraceMeanReturn_eq_survival_sum
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E) (root : F) :
    actualFiniteSetTraceMeanReturn K hK F root=
      ∑' k : ℕ,(canonicalSourceLawFrom K hK root).measure
        {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} := by
  have hA (k : ℕ) : MeasurableSet
      {ω : ℕ → E | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} :=
    (actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace_le _
      (traceBeforeReturn_stopped_measurable F root k)
  change (∫⁻ ω,∑' k : ℕ,if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
    (1 : ℝ≥0∞) else 0 ∂(canonicalSourceLawFrom K hK root).measure)=_
  rw [lintegral_tsum (fun k => (Measurable.ite (hA k) measurable_const measurable_const).aemeasurable)]
  apply tsum_congr
  intro k
  have he : (fun ω : ℕ → E => if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
      (1 : ℝ≥0∞) else 0)=
      {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [Set.indicator]
  rw [he,lintegral_indicator (hA k)]
  simp

/-- The literal source bound E(T*_x) ≤ M E(S_x), with both expectations
constructed from the actual original/observed paths. -/
theorem canonicalMeanReturnTime_le_traceMeanReturn
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F)
    (M : ℝ≥0∞) (hM : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y≤M) :
    canonicalMeanReturnTime K hK root≤M*actualFiniteSetTraceMeanReturn K hK F root := by
  have hpoint : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
      optionNatToENNReal (actualFirstReturn root.val ω)≤
        ∑' k : ℕ,if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
          actualFiniteSetExcursionDuration F root k ω else 0 := by
    filter_upwards [canonical_successiveSetReturns_finite_ae K hK F hmean root,
      actualFiniteSetTraceFirstReturn_finite_ae K hK hirr F hF hmean root] with ω hgood hS
    exact actualFirstReturn_le_trace_excursion_sum F root ω hgood hS
  have hA (k : ℕ) : MeasurableSet
      {ω : ℕ → E | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} :=
    (actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace_le _
      (traceBeforeReturn_stopped_measurable F root k)
  have hterm (k : ℕ) : Measurable (fun ω : ℕ → E =>
      if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
        actualFiniteSetExcursionDuration F root k ω else 0) :=
    Measurable.ite (hA k) (actualFiniteSetExcursionDuration_measurable F root k) measurable_const
  apply (lintegral_mono_ae hpoint).trans
  rw [lintegral_tsum (fun k => (hterm k).aemeasurable)]
  calc
    _≤∑' k : ℕ,M*(canonicalSourceLawFrom K hK root).measure
        {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} :=
      ENNReal.tsum_le_tsum (fun k => actualFiniteSetExcursion_expectation_le K hK F hmean root M hM k)
    _=M*(∑' k : ℕ,(canonicalSourceLawFrom K hK root).measure
        {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω}) := ENNReal.tsum_mul_left
    _=M*actualFiniteSetTraceMeanReturn K hK F root := by
      rw [actualFiniteSetTraceMeanReturn_eq_survival_sum]

/-- Original irreducibility and finite F excursion means force finite actual
original mean return at every chosen root in F. -/
theorem canonicalMeanReturnTime_lt_top_of_finiteSet
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    canonicalMeanReturnTime K hK root<⊤ := by
  obtain ⟨M,hMt,hM⟩ := finiteSet_excursion_mean_bound K hK F hF hmean
  exact (canonicalMeanReturnTime_le_traceMeanReturn K hK hirr F hF hmean root M hM).trans_lt
    (ENNReal.mul_lt_top hMt (actualFiniteSetTraceMeanReturn_lt_top K hK hirr F hF hmean root))

end ProSto.Markov
