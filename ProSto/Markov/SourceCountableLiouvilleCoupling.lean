import ProSto.Markov.SourceCountableRecurrentLiouville
import ProSto.Markov.DirichletSourceStoppedExpectation
import ProSto.Markov.FiniteSetTraceStoppedHistory

/-! The alternative coupling proof in French Markov lines 1388–1389.
Start a second chain at the first entrance of the first chain into y.
This time-shift coupling works also for periodic chains. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- On the canonical x-start space, the original path and its first-hit
suffix couple the full x- and y-start laws. The bounded stopped expectation
of a harmonic function is the expectation of its value at the initial
coordinate of the coupled y-start path. -/
theorem countable_recurrent_liouville_by_shift_coupling
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1)
    (hi : SourceCycleIrreducible K) (hr : CanonicalKernelRecurrent K hK)
    (f : E → ℝ) (C : ℝ≥0) (hb : ∀ z, ‖f z‖ ≤ C)
    (hh : ∀ z, (∫ w, f w ∂transitionRowMeasure K z) = f z) (x y : E) :
    let μ := (canonicalSourceLawFrom K hK x).measure
    let ν := (canonicalSourceLawFrom K hK y).measure
    let T := sourcePathFirstHit ({y} : Set E)
    let Y := constructCmRandomTimeShift T y
    Measure.map id μ = μ ∧ Measure.map Y μ = ν ∧
      (∀ᵐ ω ∂μ, ∃ t : ℕ, T ω = (t : WithTop ℕ) ∧ ∀ k, Y ω k = ω (t+k)) ∧
      (∫ ω, f (Y ω 0) ∂μ) = f x ∧ f x = f y := by
  let S := finiteSetCanonicalSourceProcess K hK x
  let R := finiteSetCanonicalSourceProcess K hK y
  let := S.probability
  let := R.probability
  let T := sourcePathFirstHit ({y} : Set E)
  let Y := constructCmRandomTimeShift T y
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T :=
    sourceMarkovProcess_firstHit_stopping S {y}
  have hvisit := liouville_original_infinite_visits S hi hr
  have hfinite : ∀ᵐ ω ∂S.measure, T ω ≠ ⊤ := by
    filter_upwards [hvisit] with ω hw htop
    obtain ⟨t,ht⟩ := (hw y).nonempty
    exact ((sourcePathFirstHit_eq_top_iff {y} ω).mp htop) ⟨t,ht⟩
  have hcouple : ∀ᵐ ω ∂S.measure, ∃ t : ℕ, T ω = (t : WithTop ℕ) ∧ ω t = y ∧
      ∀ k, Y ω k = ω (t+k) := by
    filter_upwards [hfinite] with ω hw
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    refine ⟨t,ht.symm,((sourcePathFirstHit_eq_coe_iff {y} ω t).mp ht.symm).1,?_⟩
    intro k
    simp [Y,constructCmRandomTimeShift,ht.symm]
  let H := sourceMarkovEndpointEvent S T y
  have ha : ∀ᵐ ω ∂S.measure, ω ∈ H := by
    filter_upwards [hcouple] with ω ⟨t,ht,hy,_⟩
    exact ⟨Set.mem_univ _,Set.mem_iUnion.mpr ⟨t,ht,hy⟩⟩
  have hmass : S.measure H = 1 :=
    (mem_ae_iff_prob_eq_one (sourceMarkovEndpointEvent_measurable S T hT y)).1 ha
  have hmap := sourceMarkov_unnormalized_stopped_image S T hT y univ MeasurableSet.univ
  change Measure.map Y (S.measure.restrict H) = S.measure H • R.measure at hmap
  rw [Measure.restrict_eq_self_of_ae_mem ha,hmass,one_smul] at hmap
  have hme (n : ℕ) : Measurable (fun ω : ℕ → E => f (ω n)) :=
    (measurable_of_countable f).comp (measurable_pi_apply n)
  have hint (n : ℕ) : Integrable (fun ω : ℕ → E => f (ω n)) S.measure :=
    (integrable_const (C : ℝ)).mono' (hme n).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  have hm := (markovGenerator_full_source_theorem S f ((generator_marginal_integrability_iff S f).2 hint)).1
  have hs := (source_kakutani_exit_expectation_ae S.measure _ (fun n ω => ω n) f _
    T hT hm (hint 0) (ae_of_all _ fun ω k _ => hh (ω k)) hfinite C hb).2
  have hy : (fun ω => f (Y ω 0)) =ᵐ[S.measure] stoppedValue (fun n ω => f (ω n)) T := by
    filter_upwards [hcouple] with ω ⟨t,ht,_,hk⟩
    simp only [stoppedValue,ht,hk,Nat.add_zero]
    rfl
  have hz (z : E) : (∫ ω, f (ω 0) ∂(finiteSetCanonicalSourceProcess K hK z).measure) = f z := by
    let Q := finiteSetCanonicalSourceProcess K hK z
    let := Q.probability
    have heq : (fun ω => f (ω 0)) =ᵐ[Q.measure] fun _ => f z :=
      (sourceMarkovProcess_initial_point_ae Q z rfl).mono fun _ hw => congrArg f hw
    simpa using integral_congr_ae heq
  have hval := (integral_congr_ae hy).trans (hs.trans (hz x))
  have hν : (∫ ω, f (Y ω 0) ∂S.measure) = f y := by
    have hyme : Measurable Y := measurable_constructCmRandomTimeShift T hT y
    rw [← integral_map hyme.aemeasurable (hme 0).aestronglyMeasurable,hmap]
    exact hz y
  exact ⟨Measure.map_id,hmap,hcouple.mono (fun _ ⟨t,ht,_,hk⟩ => ⟨t,ht,hk⟩),
    hval,hval.symm.trans hν⟩

end ProSto.Markov
