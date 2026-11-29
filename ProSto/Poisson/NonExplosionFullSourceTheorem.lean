import ProSto.Poisson.CtmcSourceDivergenceCriterion
import ProSto.Poisson.CtmcSourceRecurrentInitialLaw
import ProSto.Poisson.CtmcSourceAllTimesClock

/-! All conclusions of `nonexpl`, ch-poisson.tex:1489–1555, for the original
global-step exponential array independent of the original embedded chain. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem nonexpl_full_source_theorem (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    (∀ θ : ℝ, 0 < θ →
      (∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω) ∂C.measure) =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (C.trajectory ω k)) ∂C.measure) ∧
    (C.measure {ω | nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞} =
      C.measure {ω | (∑' k, ENNReal.ofReal (1 / rate (C.trajectory ω k))) = ∞}) ∧
    (((∃ c : ℝ, 0 < c ∧ ∀ s, rate s ≤ c) ∨
      (∀ s, C.initialLaw s ≠ 0 → sourceStateRecurrent C.transition C.transition_row_sum s)) →
      ∀ᵐ ω ∂C.measure,
        nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞ ∧
        ∀ t : ℝ≥0, ∃! n : ℕ,
          sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) n ≤ t ∧
          (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) (n+1)) := by
  letI := C.probability
  let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  refine ⟨?_, sourceCtmc_divergence_probability C.measure Z hZ A hA rate hr hlaw hiA hZA, ?_⟩
  · exact fun θ hθ => sourceCtmc_infinite_transform C.measure Z hZ A hA rate hr hlaw hiA hZA θ hθ
  · intro hs
    have hn : ∀ᵐ ω ∂C.measure, nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ := by
      rcases hs with ⟨c,hc,hb⟩ | hrec
      · exact sourceCtmc_nonexplosion_of_bounded_rates C.measure Z hZ A hA rate hr hlaw hiA hZA c hc hb
      · exact sourceCtmc_nonexplosion_of_reciprocal_divergence C.measure Z hZ A hA rate hr hlaw hiA hZA
          (sourceCtmc_recurrent_initial_reciprocal_divergence C hrec rate hr)
    filter_upwards [hn, sourceCtmc_waits_positive_ae C.measure Z A rate hr hlaw] with ω ht hp
    exact ⟨ht, sourceCtmc_all_times_clock Z A ω hp ht⟩

end ProSto.Poisson
