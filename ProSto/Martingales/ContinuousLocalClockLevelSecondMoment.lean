import ProSto.Martingales.ContinuousLocalDoubleLevelEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-! Removing the martingale level cap by actual eventual equality and Fatou.
The remaining clock-stopped process has a derived finite second moment. An
intrinsic bracket is still a premise of this prerequisite, not an existence
or SLLN conclusion silently assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_doubleLevel_eventually_eq {Ω : Type*}
    (M A : ℝ≥0 → Ω → ℝ) (hcM : ∀ ω, Continuous (fun t => M t ω))
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ m : ℕ in atTop,
      stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω=
      stoppedProcess M (brownianLevelHittingTime A ((n : ℝ)+1)) t ω := by
  filter_upwards [continuousLocal_level_times_escape (fun t ω => |M t ω|) ω (hcM ω).abs t]
    with m hm
  change stoppedProcess M (fun ω => min (continuousLocal_levelTime M m ω)
    (brownianLevelHittingTime A ((n : ℝ)+1) ω)) t ω=_
  erw [← stoppedProcess_stoppedProcess']
  exact stoppedProcess_eq_of_le hm

/-- Every actual positive clock-level stop has finite second moment, bounded
uniformly in deterministic time by its clock level. No L2 input or desired
moment bound for that stopped process is assumed. -/
theorem continuousLocal_clockLevel_secondMoment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (n : ℕ) (t : ℝ≥0) :
    let τ := brownianLevelHittingTime A ((n : ℝ)+1)
    MemLp (stoppedProcess M τ t) 2 P ∧
      (∫ ω, (stoppedProcess M τ t ω)^2 ∂P) ≤ (n : ℝ)+1 := by
  let τ := brownianLevelHittingTime A ((n : ℝ)+1)
  let f (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal ((stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω)^2)
  have hτ : IsStoppingTime F τ := brownianLevelHittingTime_isStoppingTime P F hcomplete A
    (fun s => (hA.adapted s).measurable) (Eventually.of_forall hcA) _
  have hg : AEStronglyMeasurable (stoppedProcess M τ t) P :=
    ((hA.local_martingale.1.stoppedProcess hcM hτ) t).mono (F.le t) |>.aestronglyMeasurable
  have hgsq : AEStronglyMeasurable (fun ω => (stoppedProcess M τ t ω)^2) P := hg.pow 2
  have hgpos : 0 ≤ᵐ[P] (fun ω => (stoppedProcess M τ t ω)^2) := Eventually.of_forall (fun ω => sq_nonneg _)
  have hf (m : ℕ) : Measurable (f m) := by
    have hs := (continuousLocal_raw_stopped_isLocal hA.local_martingale hcM _
      (continuousLocal_doubleLevel_stopping hcomplete hA hcM hcA m n)).1 t
    exact ENNReal.measurable_ofReal.comp ((hs.mono (F.le t)).measurable.pow_const 2)
  have hb (m : ℕ) : ∫⁻ ω, f m ω ∂P ≤ ENNReal.ofReal ((n : ℝ)+1) := by
    have he := continuousLocal_doubleLevel_square_expectation hcomplete hA hcM hM0 hcA hA0 m n t
    calc
      _ = ENNReal.ofReal (∫ ω, (stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω)^2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal he.1 (Eventually.of_forall (fun ω => sq_nonneg _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal he.2.2
  have hlim (ω : Ω) : liminf (fun m => f m ω) atTop=
      ENNReal.ofReal ((stoppedProcess M τ t ω)^2) := by
    apply Tendsto.liminf_eq
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [continuousLocal_doubleLevel_eventually_eq M A hcM n t ω] with m hm
    exact congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hm
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M τ t ω)^2) ∂P ≤
      ENNReal.ofReal ((n : ℝ)+1) := by
    calc
      _ = ∫⁻ ω, liminf (fun m => f m ω) atTop ∂P := by simp only [hlim]
      _ ≤ liminf (fun m => ∫⁻ ω, f m ω ∂P) atTop := lintegral_liminf_le hf
      _ ≤ _ := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hi : Integrable (fun ω => (stoppedProcess M τ t ω)^2) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable hgsq hgpos).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou
  refine ⟨(memLp_two_iff_integrable_sq hg).2 hi,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hgpos
  rw [← he] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (n : ℝ)+1)).mp hfatou

end
end ProSto.Martingales
