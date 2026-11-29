import ProSto.Martingales.ContinuousLocalCountableClockAnnouncing
import ProSto.Martingales.ContinuousLocalStoppingDiagonalEscape
import ProSto.Martingales.ContinuousLocalCumulativeStoppingMaximum
import ProSto.Martingales.ContinuousLocalOriginalClockLevelLocalizers

/-! Actual original-filtration localizers with countable raw ranges,
almost surely dominated by the actual original clock-level localizers.
All approximation and escape properties are derived from the actual QV
clock. Neither usualness nor a countable-stopping contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_originalCountableClockLocalizers_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hA : IsSourceContinuousQuadraticVariation F P M A) :
    ∃ L : SourceContinuousLocalizingSequence F P,
      (∀ n, (range (L.time n)).Countable) ∧
      ∀ᵐ ω ∂P, ∀ n, L.time n ω ≤ continuousLocal_originalClockLevelTime A n ω := by
  classical
  let τ := continuousLocal_originalClockLevelTime A
  let L₀ := continuousLocal_originalClockLocalizers hA
  have hrow (n : ℕ) := continuousLocal_countableClockAnnouncing_exists P F
    (continuousLocal_causalDiffuseClock A ((n : ℝ)+2))
    (continuousLocal_causalDiffuseClock_adapted F A hA.adapted _ (by positivity))
    (continuousLocal_causalDiffuseClock_continuous A _)
    (continuousLocal_causalDiffuseClock_monotone A _)
    (continuousLocal_causalDiffuseClock_zero A _) ((n : ℝ)+1) (by positivity)
  choose R hs hc hl using hrow
  have hlim (n : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun k => R n k ω) atTop (𝓝 (τ n ω)) :=
    (hl n).mono (fun _ h => h.2)
  obtain ⟨k,hEscape⟩ := continuousLocal_stoppingDiagonalEscape_exists P R τ
    (fun n k => (hs n k).measurable') (fun n => (L₀.stopping n).measurable') hlim L₀.diverges_ae
  let s : ℕ → Ω → ℝ≥0∞ := fun n => R n (k n)
  let L : SourceContinuousLocalizingSequence F P := {
    time := continuousLocal_stoppingRunningMax s
    stopping := continuousLocal_stoppingRunningMax_isStoppingTime F s (fun n => hs n (k n))
    monotone_ae := Eventually.of_forall (continuousLocal_stoppingRunningMax_monotone s)
    diverges_ae := hEscape.mono (fun ω hω t => (hω t).mono (fun n hn =>
      hn.trans (continuousLocal_stoppingRunningMax_ge s n ω))) }
  refine ⟨L,continuousLocal_stoppingRunningMax_countable_range s (fun n => hc n (k n)),?_⟩
  filter_upwards [ae_all_iff.mpr hl,L₀.monotone_ae] with ω hω hm
  intro n
  exact continuousLocal_stoppingRunningMax_le s τ ω hm (fun n => (hω n).1 (k n) |>.le) n

end
end ProSto.Martingales
