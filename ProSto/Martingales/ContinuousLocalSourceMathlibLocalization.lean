import ProSto.Martingales.ContinuousLocalSourceDefinitions
import Mathlib.Probability.Process.LocalProperty

/-! Compatibility with Mathlib's actual stopping-time localization framework.
The zero-stop indicator in Locally does not change a stopped centered process.
This is an interface theorem, not a bracket-existence or SLLN assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma SourceContinuousLocalizingSequence.isLocalizingSequence
    (L : SourceContinuousLocalizingSequence F P) : IsLocalizingSequence F L.time P where
  isStoppingTime := L.stopping
  mono := L.monotone_ae
  tendsto_top := by
    filter_upwards [L.diverges_ae] with ω hω
    apply (WithTop.tendsto_nhds_top_iff _).mpr
    intro t
    filter_upwards [hω (t+1)] with n hn
    exact lt_of_lt_of_le (by exact_mod_cast (lt_add_one t)) hn

lemma sourceContinuousLocalizingSequence_of_mathlib {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence F τ P) :
    ∃ L : SourceContinuousLocalizingSequence F P, L.time=τ := by
  refine ⟨⟨τ,hτ.isStoppingTime,hτ.mono,?_⟩,rfl⟩
  filter_upwards [hτ.tendsto_top] with ω hω
  intro t
  exact ((WithTop.tendsto_nhds_top_iff _).mp hω t).mono (fun _ hn => hn.le)

omit mΩ in
lemma continuousSource_centered_stopped_indicator (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t => {ω | (0 : WithTop ℝ≥0) < τ ω}.indicator
      (fun ω => M t ω-M 0 ω)) τ = stoppedProcess (fun t ω => M t ω-M 0 ω) τ := by
  funext t ω
  by_cases hω : (0 : WithTop ℝ≥0) < τ ω
  · simp [stoppedProcess,hω]
  · have hz : τ ω=0 := le_antisymm (le_of_not_gt hω) bot_le
    simp only [stoppedProcess,hz,Set.mem_ofPred_eq,lt_self_iff_false,Set.indicator_of_notMem,not_false_eq_true]
    rw [min_eq_right (show (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) from bot_le)]
    change 0=M 0 ω-M 0 ω
    ring

/-- The intrinsic source class uses the standard stopping-time localization
of its centered process. This equivalence adds no moment, usualness or
completion condition on the original probability space or filtration. -/
theorem continuousSourceLocal_iff_mathlib_locally :
    IsSourceContinuousLocalMartingale F P M ↔
      StronglyAdapted F M ∧ (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
        Locally (fun N => Martingale N F P) F (fun t ω => M t ω-M 0 ω) P := by
  constructor
  · rintro ⟨hm,hc,L,hL⟩
    refine ⟨hm,hc,L.time,L.isLocalizingSequence,?_⟩
    intro n
    change Martingale (stoppedProcess (fun t => {ω | (0 : WithTop ℝ≥0) < L.time n ω}.indicator
      (fun ω => M t ω-M 0 ω)) (L.time n)) F P
    rw [continuousSource_centered_stopped_indicator]
    exact hL n
  · rintro ⟨hm,hc,τ,hτ,hL⟩
    obtain ⟨L,he⟩ := sourceContinuousLocalizingSequence_of_mathlib hτ
    refine ⟨hm,hc,L,?_⟩
    intro n
    rw [he]
    have hh := hL n
    change Martingale (stoppedProcess (fun t => {ω | (0 : WithTop ℝ≥0) < τ n ω}.indicator
      (fun ω => M t ω-M 0 ω)) (τ n)) F P at hh
    rw [continuousSource_centered_stopped_indicator] at hh
    exact hh

end
end ProSto.Martingales
