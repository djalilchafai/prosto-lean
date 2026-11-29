import ProSto.Poisson.CtmcActualGeneratorRow

/-! Absorbing generator rows give an actual infinite next jump time under
the original continuous endpoint conditioning, including all finite n. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_actual_absorbing_jump (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (n : ℕ) (x : E) (hx : sourceCtmcGenerator rate S.transition x x = 0)
    (hpos : S.measure (sourceCtmcActualJumpEndpointEvent S A n x) ≠ 0) :
    ∀ᵐ ω ∂sourceCtmcActualJumpConditionedMeasure S A n x,
      sourceCtmcActualJumpTime S A (n+1) ω = ∞ := by
  letI := S.probability
  have hdiag := (sourceCtmcGenerator_diagonal_zero_iff rate hr S.transition S.transition_row_sum x).mp hx
  have hevent := sourceCtmcActualJumpEndpointEvent_ae_eq S A rate hr hlaw hnonexplosion n x
  have hpos' : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0 := by
    rw [← measure_congr hevent]
    exact hpos
  rw [sourceCtmcActualJumpConditionedMeasure_eq_embedded S A rate hr hlaw hnonexplosion n x]
  let T : Ω → WithTop ℕ := fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n
  let μ := sourceMarkovConditionedMeasure S T x
  have hshift : HasLaw (sourceMarkovStoppedShift S T x)
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure μ :=
    ⟨(measurable_generalPathRandomTimeShift S.trajectory
      (sourceMarkovProcess_coordinate_measurable S) T (sourceCtmcEmbeddedIndex_isStoppingTime S n) x).aemeasurable,
      sourceMarkovConditionedMeasure_shift_law S T (sourceCtmcEmbeddedIndex_isStoppingTime S n) x hpos'⟩
  have hmeas : Measurable (fun z : ℕ → E => sourceCtmcFirstExitIndex z = ⊤) :=
    measurableSet_setOfPred.mp ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage sourceCtmcFirstExitIndex_measurable)
  have habs : ∀ᵐ ω ∂μ, sourceCtmcFirstExitIndex (sourceMarkovStoppedShift S T x ω) = ⊤ :=
    (hshift.ae_iff hmeas).mpr (sourceCtmcFirstExit_absorbing_ae S.transition S.transition_row_sum x hdiag)
  have hfinite := sourceMarkovConditionedMeasure_finite_endpoint_ae S T
    (sourceCtmcEmbeddedIndex_isStoppingTime S n) x
  have hJ : ∀ᵐ ω ∂μ, ∀ k,
      sourceCtmcActualJumpTime S A k ω = sourceCtmcActualEmbeddedTime S A k ω :=
    Filter.Eventually.filter_mono (sourceCtmc_endpoint_conditioning_absolutelyContinuous S n x).ae_le
      (sourceCtmcActualJumpTime_eq_embedded_ae S A rate hr hlaw hnonexplosion)
  filter_upwards [habs,hfinite,hJ] with ω ha hf hj
  cases hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n with
  | top => exact (hf.1 hU).elim
  | coe u =>
    have hs : sourceMarkovStoppedShift S T x ω = fun i => S.trajectory ω (u+i) := by
      funext i
      change (match sourceCtmcEmbeddedIndex (S.trajectory ω) n with
        | ⊤ => x
        | (v : ℕ) => S.trajectory ω (v+i)) = _
      rw [hU]
    have hn : sourceCtmcEmbeddedIndex (S.trajectory ω) (n+1) = ⊤ := by
      rw [sourceCtmcEmbeddedIndex_next (S.trajectory ω) n u hU,← hs,ha]
      exact WithTop.add_top _
    rw [hj (n+1)]
    change sourceCtmcClockAt _ (sourceCtmcEmbeddedIndex (S.trajectory ω) (n+1)) = _
    rw [hn]
    rfl

end ProSto.Poisson
