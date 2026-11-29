import ProSto.Poisson.PpsCharacterizationActualPathLaw
import ProSto.Poisson.PpsCharacterizationRecoveredWaitMap
import Mathlib.Probability.Independence.InfinitePi

/-! Source `pps-carac` (ii) ⇒ (i): transfer the actual measurable inverse
clock through the trajectory law. The recovered waits have the full original
infinite product law, hence actual exponential marginals and independence. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def ppsSourceRecoveredWait {Ω : Type*} (N : Ω → ℝ → ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  ppsSourceRecoveredWaits (fun t : ℝ≥0 => N ω (t : ℝ)) i

theorem ppsSourceRecoveredWait_measurable {Ω : Type*} [MeasurableSpace Ω]
    (N : Ω → ℝ → ℕ) (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t)) (i : ℕ) :
    Measurable (ppsSourceRecoveredWait N i) :=
  (measurable_pi_apply i).comp (ppsSourceRecoveredWaits_measurable.comp
    (Measurable.of_eval fun t : ℝ≥0 => hN t t.prop))

theorem pps_source_recovered_wait_sequence_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    HasLaw (fun ω i => ppsSourceRecoveredWait N i ω) (sourcePoissonWaitLaw rate) P :=
  (ppsSourceRecoveredWaits_canonical_law rate hr).fun_comp
    (pps_source_poisson_increments_actual_path_law P N rate hr hN hzero hmono hII)

theorem pps_source_recovered_waits_iid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    (∀ i, HasLaw (ppsSourceRecoveredWait N i) (expMeasure rate) P) ∧
      iIndepFun (ppsSourceRecoveredWait N) P := by
  have hw := pps_source_recovered_wait_sequence_law P N rate hr hN hzero hmono hII
  have hcoord (i : ℕ) : HasLaw (ppsSourceRecoveredWait N i) (expMeasure rate) P :=
    (sourcePoissonWaitLaw_coordinate_law rate hr i).fun_comp hw
  refine ⟨hcoord, ?_⟩
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun i => (hcoord i).aemeasurable)).mpr
  rw [hw.map_eq]
  simp_rw [(hcoord _).map_eq]
  rfl

end ProSto.Poisson
