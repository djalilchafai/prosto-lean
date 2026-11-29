import ProSto.Markov.FiniteSetPositiveHit
import ProSto.Markov.SourceStrongMarkovComplete

/-! `critrecpos`: the unnormalised strong-Markov excursion identity on the
literal stopped sigma-algebra. Null conditioning events remain valid. The
excursion observable is the actual first strictly positive return to F on
the shifted original trajectory. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Nonnegative strong Markov, without division by a possibly null endpoint event. -/
theorem sourceMarkov_stoppedEvent_lintegral_unnormalized
    (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (y : E)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω in generalPathStoppedAtEndpoint S.trajectory T A y,
      f (sourceMarkovStoppedShift S T y ω) ∂S.measure)=
      S.measure (generalPathStoppedAtEndpoint S.trajectory T A y)*
        ∫⁻ z,f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum y).measure := by
  have hmap := sourceMarkov_unnormalized_stopped_image S T hT y A hA
  have hm := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T hT y
  rw [← lintegral_map hf hm,hmap,lintegral_smul_measure,smul_eq_mul]

/-- Exact factorization of one actual excursion duration on a stopped-past event. -/
theorem sourceMarkov_positiveSetExcursion_integral
    (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (y : E) (F : Set E) :
    (∫⁻ ω in generalPathStoppedAtEndpoint S.trajectory T A y,
      returnTimeCount (actualFirstPositiveSetHit F) (sourceMarkovStoppedShift S T y ω)
      ∂S.measure)=
      S.measure (generalPathStoppedAtEndpoint S.trajectory T A y)*
        canonicalMeanPositiveSetHit S.transition S.transition_row_sum F y := by
  have hf : Measurable (returnTimeCount (actualFirstPositiveSetHit F)) := by
    unfold returnTimeCount
    exact Measurable.tsum fun n => Measurable.ite
      (measurableSet_before_actualFirstPositiveSetHit F n) measurable_const measurable_const
  rw [sourceMarkov_stoppedEvent_lintegral_unnormalized S T hT A hA y _ hf]
  congr 1
  exact expectedReturnDuration_eq_lintegral_optionNatToENNReal _ _

/-- The original finite excursion-mean assumption supplies a finite bound for
all rooted excursions, including those selected by a stopped-past event. -/
theorem sourceMarkov_positiveSetExcursion_integral_lt_top
    (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (y : E) (F : Set E)
    (hm : canonicalMeanPositiveSetHit S.transition S.transition_row_sum F y<⊤) :
    (∫⁻ ω in generalPathStoppedAtEndpoint S.trajectory T A y,
      returnTimeCount (actualFirstPositiveSetHit F) (sourceMarkovStoppedShift S T y ω)
      ∂S.measure)<⊤ := by
  letI := S.probability
  rw [sourceMarkov_positiveSetExcursion_integral S T hT A hA y F]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) hm

end ProSto.Markov
