import ProSto.Markov.FiniteSetTraceSourceProcess

/-! `critrecpos`: the observed trace return has the finite actual expected
return time of the derived finite chain. This transports the whole observed
path law, rather than assuming an expectation formula for the trace. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def actualFiniteSetTraceFirstReturn (F : Set E) (root : F) (ω : ℕ → E) : Option ℕ :=
  actualFirstReturn root (actualFiniteSetTraceInF F root ω)

def actualFiniteSetTraceMeanReturn (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E) (root : F) : ℝ≥0∞ :=
  expectedReturnDuration (canonicalSourceLawFrom K hK root).measure
    (actualFiniteSetTraceFirstReturn F root)

theorem actualFiniteSetTraceMeanReturn_eq_canonical
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    actualFiniteSetTraceMeanReturn K hK F root=
      canonicalMeanReturnTime (finiteSetTraceTransition K hK F)
        (finiteSetTraceTransition_row_sum K hK F hmean) root := by
  have hm : Measurable (returnTimeCount (actualFirstReturn root)) := by
    unfold returnTimeCount
    exact Measurable.tsum fun n => Measurable.ite
      (measurableSet_before_actualFirstReturn root n) measurable_const measurable_const
  change (∫⁻ ω,returnTimeCount (actualFirstReturn root) (actualFiniteSetTraceInF F root ω)
    ∂(canonicalSourceLawFrom K hK root).measure)=_
  rw [← lintegral_map hm (actualFiniteSetTraceInF_measurable F root),
    actualFiniteSetTrace_pathLaw K hK F hmean root]
  exact expectedReturnDuration_eq_lintegral_optionNatToENNReal _ _

/-- The exact finite expectation E^x(S_x) of the actual observed trace. -/
theorem actualFiniteSetTraceMeanReturn_lt_top
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    actualFiniteSetTraceMeanReturn K hK F root<⊤ := by
  rw [actualFiniteSetTraceMeanReturn_eq_canonical K hK F hmean root]
  exact (finiteSetTrace_positive_recurrence K hK hirr F hF ⟨root,root.prop⟩ hmean).2.1 root

/-- An actual positive trace return exists almost surely; no expected-time
finiteness convention can silently discard its infinite value. -/
theorem actualFiniteSetTraceFirstReturn_finite_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,
      ∃ s,actualFiniteSetTraceFirstReturn F root ω=some s := by
  have hm : Measurable (returnTimeCount (actualFirstReturn root)) := by
    unfold returnTimeCount
    exact Measurable.tsum fun n => Measurable.ite
      (measurableSet_before_actualFirstReturn root n) measurable_const measurable_const
  have hmeas := hm.comp (actualFiniteSetTraceInF_measurable F root)
  have hfin := actualFiniteSetTraceMeanReturn_lt_top K hK hirr F hF hmean root
  change (∫⁻ ω,returnTimeCount (actualFirstReturn root) (actualFiniteSetTraceInF F root ω)
    ∂(canonicalSourceLawFrom K hK root).measure)<⊤ at hfin
  have hae := ae_lt_top hmeas hfin.ne
  filter_upwards [hae] with ω hω
  cases hs : actualFiniteSetTraceFirstReturn F root ω with
  | none =>
    have htop : returnTimeCount (actualFirstReturn root) (actualFiniteSetTraceInF F root ω)=⊤ := by
      change returnTimeCount (actualFirstReturn root) (actualFiniteSetTraceInF F root ω)=⊤
      change actualFirstReturn root (actualFiniteSetTraceInF F root ω)=none at hs
      simp [returnTimeCount,beforeReturnTime,hs]
    exact (hω.ne htop).elim
  | some s => exact ⟨s,rfl⟩

end ProSto.Markov
