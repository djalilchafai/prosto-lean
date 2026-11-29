import ProSto.Markov.FiniteRecurrenceInvarianceFullSourceTheorem
import ProSto.Markov.SourceInvariantMeasureEquilibrium

/-! A finite chain has a unique invariant probability exactly when it has
one recurrent communication class. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Finite E] [Countable E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem finiteClassMeasure_atom (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (q : sourceRecurrentClassIndex K hr) (x : E) :
    sourceRecurrentClassMeasure K hr q {x} = sourceRecurrentClassLaw K hr q x := by
  rw [sourceRecurrentClassMeasure,Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp [Measure.smul_apply]
  · intro y hy;simp [Measure.smul_apply,Measure.dirac_apply,hy]

theorem finite_unique_invariant_probability_iff_one_class (S : SourceMarkovProcess Ω E) :
    let K := S.transition
    let hr := S.transition_row_sum
    (∃! μ : Measure E, IsProbabilityMeasure μ ∧ chapterInvariantMeasure K μ) ↔
      (∃! q : Quotient (sourceCommunicationSetoid K),
        ∃ y, sourceStateRecurrent K hr y ∧ Quotient.mk (sourceCommunicationSetoid K) y=q) := by
  intro K hr
  let C := sourceRecurrentClassIndex K hr
  have law (q : C) : IsProbabilityMeasure (sourceRecurrentClassMeasure K hr q) ∧
      chapterInvariantMeasure K (sourceRecurrentClassMeasure K hr q) := by
    letI := sourceRecurrentClassMeasure_probability K hr q
    refine ⟨inferInstance,NeZero.ne _,fun _ => measure_ne_top _ _,?_⟩
    simpa only [finiteClassMeasure_atom] using (sourceRecurrentClassLaw_properties K hr q).1
  obtain ⟨x,hx⟩ := finite_source_recurrent_nonempty S
  let q₀ : C := sourceRecurrentClassIndexOfState K hr x hx
  constructor
  · rintro ⟨μ,hμ,unique⟩
    refine ⟨q₀.val,q₀.prop,?_⟩
    intro c hc
    let q : C := ⟨c,hc⟩
    have equal := (unique _ (law q₀)).trans (unique _ (law q)).symm
    have pos : 0 < sourceRecurrentClassLaw K hr q x := by
      rw [←finiteClassMeasure_atom,equal.symm,finiteClassMeasure_atom]
      exact (sourceRecurrentClassLaw_pos_iff K hr q₀ x).mpr rfl
    exact ((sourceRecurrentClassLaw_pos_iff K hr q x).mp pos).symm
  · rintro ⟨c,hc,unique⟩
    let q : C := ⟨c,hc⟩
    refine ⟨sourceRecurrentClassMeasure K hr q,law q,?_⟩
    rintro μ ⟨prob,hμ⟩
    have total := probabilityMeasure_atom_sum μ prob
    have same := sourceRecurrentClassLaw_unique K hr q (fun x => μ {x}) hμ.2.2 total (by
      intro y h
      apply finiteInvariantWeight_zero_at_transient K hr _ hμ.2.2 (total ▸ ENNReal.one_ne_top)
      apply (sourceStateTransient_iff_not_recurrent K hr y).mpr
      intro hy
      exact h (unique _ ⟨y,hy,rfl⟩))
    apply Measure.ext_of_singleton;intro y
    rw [finiteClassMeasure_atom];exact congrFun same y

end ProSto.Markov
