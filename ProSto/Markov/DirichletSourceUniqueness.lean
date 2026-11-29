import ProSto.Markov.DirichletSourceStoppedExpectation

/-! Source `dirich`: the bounded harmonic candidate is determined by its
actual first-boundary-hit expectation. All generator and good-path premises
are derived from the primitive source chain here. -/
open MeasureTheory ProSto.Martingales
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

/-- Boundedness alone supplies the source marginal L1 hypotheses. -/
theorem sourceMarkovProcess_bounded_marginal_integrable
    (S : SourceMarkovProcess Ω E) (f : E → ℝ) (C : ℝ)
    (hb : ∀ y, ‖f y‖ ≤ C) (n : ℕ) :
    Integrable f (sourceMarkovMarginalLaw S n) := by
  let := S.probability
  rw [sourceMarkovMarginalLaw_eq_actual]
  exact (integrable_const C).mono' (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all _ hb)

/-- No target martingale or harmonic-before-exit contract is an input. -/
theorem sourceMarkovProcess_bounded_harmonic_exit_expectation
    (S : SourceMarkovProcess Ω E) (D : Set E) (x : E)
    (hx : x ∈ D ∪ sourceOuterBoundary S.transition D)
    (hν : S.initialLaw = constructCmPointInitialLaw x)
    (f : E → ℝ) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C)
    (hh : ∀ y ∈ D, sourceMarkovTransitionAverage S f y = f y)
    (hfinite : ∀ᵐ ω ∂S.measure,
      sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω) ≠ ⊤) :
    Integrable (stoppedValue (fun n ω => f (S.trajectory ω n))
      (fun ω => sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω))) S.measure ∧
    (∫ ω, stoppedValue (fun n ω => f (S.trajectory ω n))
      (fun ω => sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω)) ω
      ∂S.measure) = f x := by
  let := S.probability
  have hi := sourceMarkovProcess_bounded_marginal_integrable S f C hb
  have hM := (markovGenerator_full_source_theorem S f hi).1
  have hinit : Integrable (fun ω => f (S.trajectory ω 0)) S.measure :=
    (integrable_const C).mono'
      ((measurable_of_countable f).comp (sourceMarkovProcess_coordinate_measurable S 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => hb _)
  have h := source_kakutani_exit_expectation_ae S.measure (sourceMarkovProcessFiltration S)
    (fun n ω => S.trajectory ω n) f (sourceMarkovTransitionAverage S f)
    (fun ω => sourcePathFirstHit (sourceOuterBoundary S.transition D) (S.trajectory ω))
    (sourceMarkovProcess_firstHit_stopping S _) hM hinit
    (sourceMarkovProcess_harmonic_before_exit_ae S D x hx hν f _ hh) hfinite C hb
  refine ⟨h.1, h.2.trans ?_⟩
  have he : (fun ω => f (S.trajectory ω 0)) =ᵐ[S.measure] fun _ => f x := by
    filter_upwards [sourceMarkovProcess_initial_point_ae S x hν] with ω hω
    rw [hω]
  rw [integral_congr_ae he]
  simp

end ProSto.Markov
