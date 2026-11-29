import ProSto.Markov.FiniteSetObservedTraceMeanReturn
import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! The finite-set return criterion's embedded chain on the original probability space. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

theorem finite_set_successive_returns_start {E : Type*} (F : Set E) (w : ℕ → E) :
    actualSuccessiveSetReturn F 0 w = some 0 ∧
    actualSuccessiveSetReturn F 1 w = actualFirstPositiveSetHit F w := by
  refine ⟨actualSuccessiveSetReturn_zero F w, ?_⟩
  simpa using actualSuccessiveSetReturn_step F 0 0 w (actualSuccessiveSetReturn_zero F w)

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The observed sequence really is an irreducible positive recurrent chain on F.
Its first return to its starting state has finite mean under the original law. -/
theorem finite_set_embedded_chain_on_original_space (S : SourceMarkovProcess Ω E)
    (F : Set E) (hF : F.Finite) (x : F)
    (hν : S.initialLaw = fun z => if z = x.val then 1 else 0)
    (hirr : ∀ a b : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower S.transition n a b)
    (hmean : ∀ y ∈ F, canonicalMeanPositiveSetHit S.transition S.transition_row_sum F y < ⊤) :
    let Y := actualFiniteSetTraceInF F x ∘ S.trajectory
    let Q := finiteSetTraceTransition S.transition S.transition_row_sum F
    let hQ := finiteSetTraceTransition_row_sum S.transition S.transition_row_sum F hmean
    (∃ R : SourceMarkovProcess Ω F, R.measure = S.measure ∧ R.trajectory = Y ∧ R.transition = Q) ∧
    (∀ᵐ ω ∂S.measure, ∀ k : ℕ, ∃ t, actualSuccessiveSetReturn F k (S.trajectory ω) = some t ∧
      (Y ω k).val = S.trajectory ω t) ∧
    (∀ a b : F, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower Q n a b) ∧
    CanonicalKernelRecurrent Q hQ ∧ (∀ y : F, canonicalMeanReturnTime Q hQ y < ⊤) ∧
    expectedReturnDuration S.measure (fun ω => actualFirstReturn x (Y ω)) < ⊤ := by
  intro Y Q hQ
  let K := S.transition
  have hK := S.transition_row_sum
  have hlaw := sourceMarkov_pointStart_pathLaw S K hK x hν rfl
  have hY : Measurable Y := (actualFiniteSetTraceInF_measurable F x).comp S.measurable_trajectory
  have htrace : S.measure.map Y = (canonicalSourceLawFrom Q hQ x).measure := by
    rw [show Y = actualFiniteSetTraceInF F x ∘ S.trajectory from rfl,
      ← Measure.map_map (actualFiniteSetTraceInF_measurable F x) S.measurable_trajectory, hlaw]
    exact actualFiniteSetTrace_pathLaw K hK F hmean x
  let R := sourceMarkovProcess_of_trajectory_law S.measure S.probability Y hY
    (canonicalSourceLawFrom Q hQ x) htrace
  have hpos := finiteSetTrace_positive_recurrence K hK hirr F hF ⟨x, x.prop⟩ hmean
  refine ⟨⟨R, rfl, rfl, rfl⟩, ?_, finiteSetTraceTransition_irreducible K hK F hirr,
    hpos.1, hpos.2.1, ?_⟩
  · have hgood := canonical_successiveSetReturns_finite_ae K hK F hmean x
    rw [← hlaw] at hgood
    filter_upwards [ae_of_ae_map S.measurable_trajectory.aemeasurable hgood] with ω hω
    intro k
    obtain ⟨t, ht, hmem⟩ := hω k
    exact ⟨t, ht, congrArg Subtype.val (actualFiniteSetTraceInF_of_finite F x _ k t ht hmem)⟩
  · have hm : Measurable (returnTimeCount (actualFirstReturn x)) := by
      unfold returnTimeCount
      exact Measurable.tsum fun n => Measurable.ite
        (measurableSet_before_actualFirstReturn x n) measurable_const measurable_const
    change (∫⁻ ω, returnTimeCount (actualFirstReturn x) (Y ω) ∂S.measure) < ⊤
    rw [← lintegral_map hm hY, htrace]
    change expectedReturnDuration (canonicalSourceLawFrom Q hQ x).measure (actualFirstReturn x) < ⊤
    rw [expectedReturnDuration_eq_lintegral_optionNatToENNReal]
    exact hpos.2.1 x

end ProSto.Markov
