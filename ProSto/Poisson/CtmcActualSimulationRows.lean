import ProSto.Poisson.CtmcActualAbsorbingJump

/-! All scalar and joint simulation clauses of carac-L on its literal
continuous endpoint event. Whole-path uniqueness is a separate remaining
stage; this module deliberately does not claim the full source theorem. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcActualHoldingDuration (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (sourceCtmcActualJumpTime S A (n+1) ω - sourceCtmcActualJumpTime S A n ω).toReal

def sourceCtmcActualNextJumpState (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : E :=
  sourceCtmcActualPath S A ω (sourceCtmcActualJumpTime S A (n+1) ω).toNNReal

theorem carac_L_actual_nonabsorbing_rows (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (n : ℕ) (x : E) (hx : sourceCtmcGenerator rate S.transition x x ≠ 0)
    (hpos : S.measure (sourceCtmcActualJumpEndpointEvent S A n x) ≠ 0) :
    IsProbabilityMeasure (sourceCtmcActualJumpConditionedMeasure S A n x) ∧
    (∀ᵐ ω ∂sourceCtmcActualJumpConditionedMeasure S A n x,
      sourceCtmcActualJumpTime S A (n+1) ω ≠ ∞) ∧
    IndepFun (sourceCtmcActualHoldingDuration S A n) (sourceCtmcActualNextJumpState S A n)
      (sourceCtmcActualJumpConditionedMeasure S A n x) ∧
    HasLaw (sourceCtmcActualHoldingDuration S A n)
      (expMeasure (- sourceCtmcGenerator rate S.transition x x))
      (sourceCtmcActualJumpConditionedMeasure S A n x) ∧
    (∀ y : E, y ≠ x → (sourceCtmcActualJumpConditionedMeasure S A n x)
      {ω | sourceCtmcActualNextJumpState S A n ω = y} =
      ENNReal.ofReal (- sourceCtmcGenerator rate S.transition x y / sourceCtmcGenerator rate S.transition x x)) := by
  have hx' := (sourceCtmcGenerator_diagonal_ne_zero_iff rate hr S.transition S.transition_row_sum x).mp hx
  have he := sourceCtmcActualJumpEndpointEvent_ae_eq S A rate hr hlaw hnonexplosion n x
  have hp : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0 := by
    rw [← measure_congr he]
    exact hpos
  have hμ := sourceCtmcActualJumpConditionedMeasure_eq_embedded S A rate hr hlaw hnonexplosion n x
  have hprob : IsProbabilityMeasure (sourceCtmcActualJumpConditionedMeasure S A n x) := by
    rw [hμ]
    exact sourceMarkovConditionedMeasure_probability S _ x hp
  letI := hprob
  have hrowprob := sourceCtmcDiscreteExitMeasure_probability S.transition S.transition_row_sum x hx'
  letI := hrowprob
  have hrate : 0 < - sourceCtmcGenerator rate S.transition x x := by
    rw [sourceCtmcGenerator_exit_rate rate S.transition S.transition_row_sum x]
    have hp0 := sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum x hx'
    exact mul_pos (by exact_mod_cast (pos_iff_ne_zero.mpr hp0)) (hr x)
  letI := isProbabilityMeasure_expMeasure hrate
  obtain ⟨hfinite,hpair⟩ := sourceCtmc_actual_holding_exit_conditional S A hA rate hr hlaw hi hZA hnonexplosion n x hx' hp
  rw [← hμ] at hfinite hpair
  rw [← sourceCtmcGenerator_exit_rate rate S.transition S.transition_row_sum x] at hpair
  have hp' : HasLaw (fun ω => (sourceCtmcActualHoldingDuration S A n ω,sourceCtmcActualNextJumpState S A n ω))
      ((expMeasure (- sourceCtmcGenerator rate S.transition x x)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x)) (sourceCtmcActualJumpConditionedMeasure S A n x) := hpair
  have hD : HasLaw (sourceCtmcActualHoldingDuration S A n)
      (expMeasure (- sourceCtmcGenerator rate S.transition x x))
      (sourceCtmcActualJumpConditionedMeasure S A n x) := measurePreserving_fst.hasLaw.fun_comp hp'
  have hY : HasLaw (sourceCtmcActualNextJumpState S A n) (sourceCtmcDiscreteExitMeasure S.transition x)
      (sourceCtmcActualJumpConditionedMeasure S A n x) := measurePreserving_snd.hasLaw.fun_comp hp'
  refine ⟨hprob,hfinite,(indepFun_iff_hasLaw_prodMk_prod hD hY).mpr hp',hD,?_⟩
  intro y hy
  have ha := congrArg (fun μ : Measure E => μ {y}) hY.map_eq
  rw [Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton y)] at ha
  exact ha.trans (sourceCtmcGenerator_exit_destination rate hr S.transition S.transition_row_sum x hx' y hy)

end ProSto.Poisson
