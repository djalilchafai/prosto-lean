import ProSto.Poisson.CtmcActualHoldingExitConditional

/-! The endpoint event in the printed theorem is the actual continuous
{S_n<infinity,X_(S_n)=x} event. It agrees almost surely with the derived
embedded-chain event, so their normalized conditional measures coincide. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

theorem sourceCtmc_actual_endpoint_iff {E : Type*} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (z : ℕ → E) (w : ℕ → ℝ) (hp : ∀ k, 0 < w k)
    (hb : ∀ b : ℝ, ∃ k, b < sourcePoissonArrival w k) (n : ℕ) (x : E) :
    (sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) n ≠ ∞ ∧
      sourceCtmcClockPath z w (sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) n).toNNReal = x) ↔
        z ∈ sourceCtmcEmbeddedEndpointSet n x := by
  have hJ := congrFun (sourceCtmcContinuousJumpTimes_eq_embedded z w hp hb) n
  cases hU : sourceCtmcEmbeddedIndex z n with
  | top =>
    have ht : sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) n = ∞ := by
      rw [hJ]
      simp [sourceCtmcEmbeddedClock,hU,sourceCtmcClockAt]
    simp [ht,sourceCtmcEmbeddedEndpointSet,hU]
  | coe u =>
    have ht : sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) n =
        (sourceCtmcArrivalNN w hp u : ℝ≥0∞) := by
      rw [hJ]
      change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) = _
      rw [hU]
      exact sourceCtmcClockAt_eq_arrivalNN w hp u
    rw [ht,ENNReal.toNNReal_coe,sourceCtmcClockPath_at_arrival z w hp hb u]
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨u,hU,hx.2⟩
    · intro hx
      obtain ⟨v,hv,hx⟩ := mem_iUnion.mp hx
      have he : u = v := WithTop.coe_injective (hU.symm.trans hv)
      exact ⟨ENNReal.coe_ne_top,by simpa [he] using hx⟩

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcActualJumpEndpointEvent (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (x : E) : Set Ω :=
  {ω | sourceCtmcActualJumpTime S A n ω ≠ ∞ ∧
    sourceCtmcActualPath S A ω (sourceCtmcActualJumpTime S A n ω).toNNReal = x}

def sourceCtmcActualJumpConditionedMeasure (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (x : E) : Measure Ω :=
  (S.measure (sourceCtmcActualJumpEndpointEvent S A n x))⁻¹ •
    S.measure.restrict (sourceCtmcActualJumpEndpointEvent S A n x)

theorem sourceCtmcActualJumpEndpointEvent_ae_eq (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (n : ℕ) (x : E) :
    sourceCtmcActualJumpEndpointEvent S A n x =ᵐ[S.measure]
      sourceMarkovEndpointEvent S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x := by
  letI := S.probability
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  filter_upwards [hp,hnonexplosion] with ω hp hn
  apply propext
  have hb := sourceCtmc_arrivals_unbounded (fun k ω => S.trajectory ω k) A ω hp hn
  have h := sourceCtmc_actual_endpoint_iff (S.trajectory ω)
    (fun k => sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω) hp hb n x
  have hpath : sourceCtmcActualPath S A ω = sourceCtmcClockPath (S.trajectory ω)
      (fun k => sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω) := rfl
  simp only [sourceCtmcActualJumpEndpointEvent, mem_ofPred_eq, sourceCtmcActualJumpTime, hpath]
  simpa [sourceCtmcActualJumpEndpointEvent,sourceCtmcActualJumpTime,sourceCtmcActualPath,
    sourceCtmcState,sourceCtmcClockPath,sourceCtmcEmbeddedEndpointSet,
    generalPathStoppedAtEndpoint,generalPathFiniteStoppedEndpoint] using h

theorem sourceCtmcActualJumpConditionedMeasure_eq_embedded (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (n : ℕ) (x : E) :
    sourceCtmcActualJumpConditionedMeasure S A n x =
      sourceMarkovConditionedMeasure S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x := by
  have he := sourceCtmcActualJumpEndpointEvent_ae_eq S A rate hr hlaw hnonexplosion n x
  unfold sourceCtmcActualJumpConditionedMeasure sourceMarkovConditionedMeasure
    generalPathEndpointConditionedMeasure
  rw [measure_congr he,Measure.restrict_congr_set he]

end ProSto.Poisson
