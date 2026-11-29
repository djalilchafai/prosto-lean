import ProSto.Poisson.PpsCharacterizationLiteralJumpEvent
import ProSto.Poisson.PpsCharacterizationCountingToIncrements
import ProSto.Poisson.PpsCharacterizationIncrementsToInfinitesimal
import ProSto.Poisson.PpsCharacterizationInfinitesimalToIncrements
import ProSto.Poisson.PpsCharacterizationIncrementsToCounting
import Mathlib.Tactic.TFAE

/-!
# Full source `pps-carac`, all three equivalent clauses

`ch-poisson.tex:827–943`. Under exactly the source's measurable-process,
zero-start, almost surely nondecreasing/right-continuous path assumptions,
the iid exponential counting representation, independent Poisson increments,
and independent infinitesimal Bernoulli increments are equivalent.

The implications follow the printed order: weak Markov plus Gamma-derived
marginals; exact Poisson zero/one atoms and small-o; uniform convolution and
ODEs for shifted processes; trajectory-law determination and actual measurable
infimum hitting-time differences. Recovered waits have an actual iid law and
reconstruct the given process simultaneously at every nonnegative time.
No increment law, waiting law, recursion, or law-transfer target is an extra
premise beyond its literal source clause. Negative-time values are unrestricted.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_carac_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) :
    List.TFAE [PpsSourceCounting P N rate, PpsSourcePoissonIncrements P N rate,
      PpsSourceInfinitesimalBernoulli P N rate] := by
  tfae_have 1 → 2 := pps_source_counting_implies_poisson_increments P N rate hr
  tfae_have 2 → 3 := pps_source_poisson_increments_implies_infinitesimal P N rate hr
  tfae_have 3 → 2 := pps_source_infinitesimal_implies_poisson_increments P N rate hr hN hmono
  tfae_have 2 → 1 := pps_source_poisson_increments_implies_counting P N rate hr hN hzero hmono hcont
  tfae_finish

/-- The reverse implication constructs these particular actual inter-hit
waits; it does not merely produce another process with the same cylinder law. -/
theorem pps_carac_actual_recovered_clock_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    (∀ i, Measurable (ppsSourceRecoveredWait N i)) ∧
    HasLaw (fun ω i => ppsSourceRecoveredWait N i ω) (sourcePoissonWaitLaw rate) P ∧
    (∀ i, HasLaw (ppsSourceRecoveredWait N i) (expMeasure rate) P) ∧
    iIndepFun (ppsSourceRecoveredWait N) P ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → N ω t = sourcePoissonCount (fun i => ppsSourceRecoveredWait N i ω) t) ∧
    (∀ᵐ ω ∂P, ∀ i : ℕ, ppsSourceRecoveredWait N i ω =
      ENNReal.toReal (PpsFirstHitTime.firstHitTime (fun t : ℝ≥0 => N ω (t : ℝ)) (i+1)) -
      ENNReal.toReal (PpsFirstHitTime.firstHitTime (fun t : ℝ≥0 => N ω (t : ℝ)) i)) := by
  have hiid := pps_source_recovered_waits_iid P N rate hr hN hzero hmono hII
  refine ⟨ppsSourceRecoveredWait_measurable N hN,
    pps_source_recovered_wait_sequence_law P N rate hr hN hzero hmono hII, hiid.1, hiid.2,
    pps_source_recovered_clock_representation P N rate hr hN hzero hmono hcont hII, ?_⟩
  filter_upwards [hmono, hcont] with ω hm hc
  exact fun i => congrFun (ppsSourceRecoveredWaits_eq_firstHit_differences
    (fun t : ℝ≥0 => N ω (t : ℝ)) (pps_nonnegative_path_monotone (N ω) hm)
      (pps_nonnegative_path_rightContinuous (N ω) hc)) i

end ProSto.Poisson
