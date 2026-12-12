import ProSto.Gaussian.RejectionSamplerSelectedMeasure
import ProSto.Markov.SourceDiscreteGeneratorSemigroup
import ProSto.Markov.SourceGibbsMetropolisSimulation
import Mathlib.Probability.Distributions.Uniform

/-! Exact sampling cost when a uniform draw from a finite ambient space must
satisfy a constraint. -/
open MeasureTheory ProbabilityTheory Set ProSto.Gaussian
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

private instance uniformOfFinset_univ_probability {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  classical
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact ENNReal.div_self (by simp) (by simp)
variable {E : Type*} [Fintype E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem constrained_uniform_rejection_cost (A : Finset E) (ne : A.Nonempty) (energy : ℝ) :
    let Q := Measure.uniformOfFinset (Finset.univ : Finset E)
    let P := rejectionSamplerIidLaw Q
    let T := fun ω => (rejectionSamplerIndex (A : Set E) ω)+1
    let p := rejectionSamplerSuccessParameter Q (A : Set E)
    IsProbabilityMeasure (gibbsMeasure (fun _ : A => energy)) ∧
      (∀ x : A, (gibbsMeasure (fun _ : A => energy)).real {x} = (A.card : ℝ)⁻¹) ∧
      Q[|(A : Set E)] = Measure.uniformOfFinset A ∧
      (p:ℝ) = A.card / (Fintype.card E : ℝ) ∧
      (∀ᵐ ω ∂P, rejectionSamplerFirstTime (A : Set E) ω < ⊤) ∧
      HasLaw T ((geometricMeasure p).map Nat.succ) P ∧
      Integrable (fun ω => (T ω : ℝ)) P ∧ (∫ ω, (T ω : ℝ) ∂P) = Fintype.card E / (A.card : ℝ) := by
  classical
  intro Q P T p
  let : Nonempty A := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have mA := (A : Set E).to_countable.measurableSet
  have size : Q (A : Set E) = (A.card : ℝ≥0∞) / Fintype.card E := by
    rw [show Q (A : Set E) = _ from Measure.uniformOfFinset_apply (A : Set E)]
    simp [Finset.card_univ]
  have sp : (p : ℝ) = A.card / (Fintype.card E : ℝ) := by
    dsimp only [p,rejectionSamplerSuccessParameter,Measure.real]
    rw [size];simp
  have prop : 0 < (p:ℝ) := by rw [sp];exact div_pos (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have pos : Q (A:Set E) ≠ 0 := by
    rw [←rejectionSampler_parameter_measure];exact (ENNReal.ofReal_pos.mpr prop).ne'
  have law := rejectionSampler_index_geometric_hasLaw Q (A : Set E) mA pos
  have tLaw := (hasLaw_map (P:=geometricMeasure p) (measurable_of_countable Nat.succ).aemeasurable).comp law
  have geom := positive_geometric_series_and_mean p prop
  have c := metropolis_constant_energy_uniform (E := A) energy
  refine ⟨c.1,by simpa only [Fintype.card_coe] using c.2,?_,sp,rejectionSampler_termination_ae Q _ mA pos,
    tLaw,tLaw.integrable_comp geom.2.1,?_⟩
  · apply Measure.ext_of_singleton;intro x
    let : IsProbabilityMeasure (Q[|(A:Set E)]) := cond_isProbabilityMeasure pos
    have : IsFiniteMeasure (Measure.uniformOfFinset A) := by
      constructor
      rw [Measure.uniformOfFinset_apply]
      exact ENNReal.div_lt_top (by simp) (by simpa using ne.ne_empty)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [cond_apply mA,size]
    by_cases hx : x ∈ A
    · have ev : (A : Set E) ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
      rw [ev,show Q {x} = _ from Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
      rw [Measure.uniformOfFinset_apply_singleton_of_mem hx]
      simp
      field_simp
    · have ev : (A : Set E) ∩ {x} = ∅ := by ext z;by_cases h : z=x <;> simp_all
      rw [ev,measure_empty,mul_zero]
      rw [Measure.uniformOfFinset_apply_singleton_of_notMem hx]
  · rw [show (∫ ω, (T ω : ℝ) ∂P) = _ from tLaw.integral_comp (f:=fun n : ℕ => (n : ℝ))
      (measurable_of_countable _).aestronglyMeasurable,geom.2.2,sp,one_div,inv_div]
end ProSto.Markov
