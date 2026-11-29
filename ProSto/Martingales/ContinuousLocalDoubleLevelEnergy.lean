import ProSto.Martingales.ContinuousLocalStoppedIntrinsicBracket
import ProSto.Martingales.ContinuousLocalLevelLocalizers

/-! Finite energy identities are derived at actual simultaneous martingale
and clock level hits. The clocks and compensated-square martingales are
constructed; no energy or optional-identity contract is assumed. This still
presupposes an existing intrinsic bracket and does not prove its existence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_stopped_before_level_bound {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => X t ω))
    (h0 : ∀ ω, X 0 ω=0) (a : ℝ) (ha : 0 < a)
    (τ : Ω → WithTop ℝ≥0) (hτ : ∀ ω, τ ω ≤ brownianLevelHittingTime X a ω)
    (t : ℝ≥0) (ω : Ω) : stoppedProcess X τ t ω ≤ a := by
  rw [continuousLocal_stopped_cap_value X τ t ω]
  apply continuousLocal_level_before_bound X ω (hc ω) (h0 ω) a ha
  have hne : min (τ ω) (t : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  erw [ENNReal.coe_toNNReal hne]
  exact (min_le_left _ _).trans (hτ ω)

def continuousLocal_doubleLevelTime {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ) (m n : ℕ) :
    Ω → WithTop ℝ≥0 := fun ω => min (continuousLocal_levelTime M m ω)
      (brownianLevelHittingTime A ((n : ℝ)+1) ω)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_doubleLevel_stopping
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω))
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (m n : ℕ) :
    IsStoppingTime F (continuousLocal_doubleLevelTime M A m n) := by
  exact (continuousLocal_levelTime_stopping hcomplete hA.local_martingale hcM m).min
    (brownianLevelHittingTime_isStoppingTime P F hcomplete A
      (fun t => (hA.adapted t).measurable) (Eventually.of_forall hcA) _)

lemma continuousLocal_doubleLevel_M_bound
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (m n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess M (continuousLocal_doubleLevelTime M A m n) t ω| ≤ (m : ℝ)+1 := by
  have hh := continuousLocal_stopped_before_level_bound (fun t ω => |M t ω|)
    (fun ω => (hcM ω).abs) (fun ω => by rw [hM0 ω,abs_zero]) ((m : ℝ)+1) (by positivity)
    (continuousLocal_doubleLevelTime M A m n) (fun ω => min_le_left _ _) t ω
  exact hh

lemma continuousLocal_doubleLevel_A_bounds
    (hA : IsSourceContinuousBracket F P M A)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (m n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      0 ≤ stoppedProcess A (continuousLocal_doubleLevelTime M A m n) t ω ∧
      stoppedProcess A (continuousLocal_doubleLevelTime M A m n) t ω ≤ (n : ℝ)+1 := by
  filter_upwards [hA.monotone_ae] with ω hω
  intro t
  refine ⟨?_,continuousLocal_stopped_before_level_bound A hcA hA0 _ (by positivity)
    (continuousLocal_doubleLevelTime M A m n) (fun ω => min_le_right _ _) t ω⟩
  rw [continuousLocal_stopped_cap_value A (continuousLocal_doubleLevelTime M A m n) t ω]
  exact (hA0 ω).symm.le.trans (hω (show (0 : ℝ≥0) ≤ _ from bot_le))

/-- The actual double-stopped centered square has expectation equal to its
actual stopped clock, and hence uniformly bounded by the clock level. -/
theorem continuousLocal_doubleLevel_square_expectation
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (m n : ℕ) (t : ℝ≥0) :
    let τ := continuousLocal_doubleLevelTime M A m n
    Integrable (fun ω => (stoppedProcess M τ t ω)^2) P ∧
    (∫ ω, (stoppedProcess M τ t ω)^2 ∂P)=∫ ω, stoppedProcess A τ t ω ∂P ∧
    (∫ ω, (stoppedProcess M τ t ω)^2 ∂P) ≤ (n : ℝ)+1 := by
  let τ := continuousLocal_doubleLevelTime M A m n
  have hτ := continuousLocal_doubleLevel_stopping hcomplete hA hcM hcA m n
  have hPair := continuousLocal_raw_stopped_intrinsicBracket hA hcM hcA τ hτ
  have hMb := continuousLocal_doubleLevel_M_bound (A := A) hcM hM0 m n
  have hAb := continuousLocal_doubleLevel_A_bounds hA hcA hA0 m n
  have hiM : Integrable (fun ω => (stoppedProcess M τ t ω)^2) P := by
    apply (MemLp.of_bound (((hPair.local_martingale.1 t).pow 2).mono (F.le t)).aestronglyMeasurable
      (((m : ℝ)+1)^2) (Eventually.of_forall (fun ω => ?_)) :
        MemLp (fun ω => (stoppedProcess M τ t ω)^2) 1 P).integrable le_rfl
    rw [Real.norm_eq_abs,abs_sq]
    nlinarith [hMb t ω,abs_nonneg (stoppedProcess M τ t ω),sq_abs (stoppedProcess M τ t ω)]
  have hiA : Integrable (stoppedProcess A τ t) P := by
    apply (MemLp.of_bound ((hPair.adapted t).mono (F.le t)).aestronglyMeasurable ((n : ℝ)+1)
      (hAb.mono (fun ω hω => ?_)) : MemLp (stoppedProcess A τ t) 1 P).integrable le_rfl
    rw [Real.norm_eq_abs,abs_of_nonneg (hω t).1]
    exact (hω t).2
  have hQ : Martingale (fun s ω => (stoppedProcess M τ s ω-stoppedProcess M τ 0 ω)^2-
      stoppedProcess A τ s ω) F P := by
    apply continuousLocal_bounded_isMartingale hPair.compensated_local (((m : ℝ)+1)^2+(n : ℝ)+1)
    filter_upwards [hAb] with ω hω
    intro s
    have hz : stoppedProcess M τ 0 ω=0 := by rw [continuousLocal_raw_stopped_zero M τ,hM0 ω]
    rw [hz,sub_zero,abs_le]
    have hms := hMb s ω
    have has := hω s
    constructor <;> nlinarith [abs_nonneg (stoppedProcess M τ s ω),sq_abs (stoppedProcess M τ s ω)]
  have he := hQ.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  have hz : (fun ω => (stoppedProcess M τ 0 ω-stoppedProcess M τ 0 ω)^2-
      stoppedProcess A τ 0 ω)=(fun _ => (0 : ℝ)) := by
    funext ω
    rw [sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_sub,
      continuousLocal_raw_stopped_zero A τ,hA0 ω,neg_zero]
  rw [hz,integral_zero] at he
  have heq : (∫ ω, (stoppedProcess M τ t ω)^2 ∂P)=∫ ω, stoppedProcess A τ t ω ∂P := by
    have hfun : (fun ω => (stoppedProcess M τ t ω-stoppedProcess M τ 0 ω)^2-
        stoppedProcess A τ t ω)=(fun ω => (stoppedProcess M τ t ω)^2-stoppedProcess A τ t ω) := by
      funext ω
      rw [continuousLocal_raw_stopped_zero M τ,hM0 ω,sub_zero]
    rw [hfun,integral_sub hiM hiA] at he
    linarith
  refine ⟨hiM,heq,?_⟩
  rw [heq]
  calc
    _ ≤ ∫ ω, ((n : ℝ)+1) ∂P := integral_mono_ae hiA (integrable_const _)
      (hAb.mono (fun ω hω => (hω t).2))
    _ = (n : ℝ)+1 := by simp

end
end ProSto.Martingales
