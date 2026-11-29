import ProSto.Martingales.ContinuousLocalClockLevelSecondMoment
import ProSto.Martingales.ContinuousLocalSecondMomentSeminorm

/-! Clock-level stopped true martingales derived from actual level hits,
finite energy and uniform integrability. The input is an intrinsic bracket
pair; neither a stopped-martingale nor a target convergence contract is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_doubleLevel_martingale
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (m n : ℕ) :
    Martingale (stoppedProcess M (continuousLocal_doubleLevelTime M A m n)) F P := by
  apply continuousLocal_bounded_isMartingale
    (continuousLocal_raw_stopped_isLocal hA.local_martingale hcM _
      (continuousLocal_doubleLevel_stopping hcomplete hA hcM hcA m n)) ((m : ℝ)+1)
  exact Eventually.of_forall (fun ω t => continuousLocal_doubleLevel_M_bound hcM hM0 m n t ω)

lemma continuousLocal_doubleLevel_setIntegral_limit
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (n : ℕ) (t : ℝ≥0) (E : Set Ω) :
    Tendsto (fun m => ∫ ω in E, stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω ∂P)
      atTop (𝓝 (∫ ω in E, stoppedProcess M (brownianLevelHittingTime A ((n : ℝ)+1)) t ω ∂P)) := by
  let f (m : ℕ) : Ω → ℝ := stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t
  let g : Ω → ℝ := stoppedProcess M (brownianLevelHittingTime A ((n : ℝ)+1)) t
  let C : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ)+1)^((1 : ℝ)/2)
  have hfg (m : ℕ) : MemLp (f m) 2 P := by
    exact (memLp_two_iff_integrable_sq
      (((continuousLocal_doubleLevel_martingale hcomplete hA hcM hM0 hcA m n).stronglyMeasurable t).mono
        (F.le t)).aestronglyMeasurable).2
      (continuousLocal_doubleLevel_square_expectation hcomplete hA hcM hM0 hcA hA0 m n t).1
  have hg : MemLp g 2 P := (continuousLocal_clockLevel_secondMoment hcomplete hA hcM hM0 hcA hA0 n t).1
  have hbound (m : ℕ) : eLpNorm (f m) 2 P ≤ C :=
    continuousLocal_eLpNorm_two_of_square_bound P (f m) (hfg m) ((n : ℝ)+1)
      (continuousLocal_doubleLevel_square_expectation hcomplete hA hcM hM0 hcA hA0 m n t).2.2
  have hui : UnifIntegrable f 1 (P.restrict E) := by
    apply continuousLocal_unifIntegrable_of_uniform_two (P.restrict E) f
      (fun m => (hfg m).aestronglyMeasurable.restrict) C (by dsimp [C]; finiteness)
    intro m
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound m)
  have hlim : ∀ᵐ ω ∂P.restrict E, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)) :=
    Eventually.of_forall (fun ω => tendsto_nhds_of_eventually_eq
      (continuousLocal_doubleLevel_eventually_eq M A hcM n t ω))
  have hg1 : MemLp g 1 (P.restrict E) := (hg.mono_exponent (by norm_num)).mono_measure Measure.restrict_le_self
  have hlp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun m => (hfg m).aestronglyMeasurable.restrict) hg1 hui hlim
  have hl1 : Tendsto (fun m => ∫⁻ ω, ‖f m ω-g ω‖ₑ ∂P.restrict E) atTop (𝓝 0) := by
    have he (m : ℕ) : eLpNorm (f m-g) 1 (P.restrict E)=∫⁻ ω, ‖f m ω-g ω‖ₑ ∂P.restrict E :=
      eLpNorm_one_eq_lintegral_enorm ((hfg m).aestronglyMeasurable.restrict.sub hg1.aestronglyMeasurable)
    simpa only [he] using hlp
  exact tendsto_integral_of_L1 g hg1.aestronglyMeasurable
    (Eventually.of_forall (fun m => ((hfg m).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn)) hl1

/-- The clock-level stopped process is an actual true martingale, with no
caller-supplied moment or stopped conditional-expectation assumption. -/
theorem continuousLocal_clockLevel_martingale
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (n : ℕ) : Martingale (stoppedProcess M (brownianLevelHittingTime A ((n : ℝ)+1))) F P := by
  let τ := brownianLevelHittingTime A ((n : ℝ)+1)
  have hτ := brownianLevelHittingTime_isStoppingTime P F hcomplete A
    (fun s => (hA.adapted s).measurable) (Eventually.of_forall hcA) ((n : ℝ)+1)
  have hadapt := hA.local_martingale.1.stoppedProcess hcM hτ
  have hi (t : ℝ≥0) : Integrable (stoppedProcess M τ t) P :=
    (continuousLocal_clockLevel_secondMoment hcomplete hA hcM hM0 hcA hA0 n t).1.integrable (by norm_num)
  refine ⟨hadapt,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    have hs := continuousLocal_doubleLevel_setIntegral_limit hcomplete hA hcM hM0 hcA hA0 n s E
    have ht := continuousLocal_doubleLevel_setIntegral_limit hcomplete hA hcM hM0 hcA hA0 n t E
    have he : (fun m => ∫ ω in E, stoppedProcess M (continuousLocal_doubleLevelTime M A m n) s ω ∂P)=
        (fun m => ∫ ω in E, stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω ∂P) :=
      funext (fun m => (continuousLocal_doubleLevel_martingale hcomplete hA hcM hM0 hcA m n).setIntegral_eq hst hE)
    rw [he] at hs
    exact tendsto_nhds_unique hs ht
  · exact (hadapt s).aestronglyMeasurable

end
end ProSto.Martingales
