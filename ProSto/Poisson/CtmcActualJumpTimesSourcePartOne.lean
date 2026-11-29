import ProSto.Poisson.CtmcActualContinuousJumps

/-! Part (i) of the literal generator simulation theorem, with the continuous
jump times defined by the printed strict-future infimum. Original construction
and its explicitly assumed nonexplosion are the only probabilistic inputs. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcActualPath (S : SourceMarkovProcess Ω E) (A : E × ℕ → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) : E :=
  sourceCtmcState (fun k ω => S.trajectory ω k) A t ω

def sourceCtmcActualJumpTime (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  sourceCtmcContinuousJumpTimes (sourceCtmcActualPath S A ω) n

theorem sourceCtmcActualJumpTime_eq_embedded_ae (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞) :
    ∀ᵐ ω ∂S.measure, ∀ n,
      sourceCtmcActualJumpTime S A n ω = sourceCtmcActualEmbeddedTime S A n ω := by
  letI := S.probability
  have hpos := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  filter_upwards [hpos, hnonexplosion] with ω hp ht
  have hu := sourceCtmc_arrivals_unbounded (fun k ω => S.trajectory ω k) A ω hp ht
  intro n
  exact congrFun (sourceCtmcContinuousJumpTimes_eq_embedded (S.trajectory ω) _ hp hu) n

/-- Literal carac-L(i), for the actual process and infimum-defined jump times.
The limit is the original total clock, not a separately constructed jump clock. -/
theorem carac_L_actual_jump_times_part_one (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞) :
    ∀ᵐ ω ∂S.measure, Monotone (fun n => sourceCtmcActualJumpTime S A n ω) ∧
      Tendsto (fun n => sourceCtmcActualJumpTime S A n ω) atTop
        (𝓝 (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω)) := by
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae S A rate hr hlaw hnonexplosion,
    sourceCtmcActualEmbeddedTime_limit S A rate hr hlaw hnonexplosion] with ω he hlim
  simpa only [he] using hlim

end ProSto.Poisson
