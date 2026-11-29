import ProSto.Martingales.ContinuousLocalStoppedLeftSumAdaptation
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess
import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Raw stopped adaptation of the actual finite-sum liminf candidate on the
original filtration. The input's actual stopped adaptation is used directly;
neither raw continuity nor completion nor any convergence contract is needed.
For the source localizers this adaptation is derived from their genuine
centered stopped martingales, including arbitrary finite initial values. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
set_option maxHeartbeats 0

 theorem continuousLocal_globalDyadicLeft_stopped_adapted {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hm : StronglyAdapted F M)
    (hs : StronglyAdapted F (stoppedProcess M τ)) (n : ℕ) :
    StronglyAdapted F (stoppedProcess (continuousLocal_globalDyadicLeft M n) τ) := by
  intro t
  let J := Nat.ceil (t : ℝ)
  have ht : t ≤ (J : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  have he : stoppedProcess (continuousLocal_globalDyadicLeft M n) τ t=
      stoppedProcess (continuousLocal_physicalLeftProcess M J n) τ t := by
    funext ω
    rw [continuousLocal_stopped_cap_value,continuousLocal_stopped_cap_value]
    have hfin : min (τ ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hcap : ENNReal.toNNReal (min (τ ω) (t : WithTop ℝ≥0)) ≤ t := by
      apply ENNReal.coe_le_coe.mp
      erw [ENNReal.coe_toNNReal hfin]
      exact min_le_right _ _
    exact congrFun (continuousLocal_globalDyadicLeft_on_horizon M n J _ (hcap.trans ht)) ω
  rw [he]
  exact continuousLocal_stopped_simpleLeftSum_adapted F M τ hm hs
    (continuousLocal_physicalDyadicTime n) (continuousLocal_physicalDyadicTime_mono n)
    (J*(2 : ℕ)^n) t

 theorem continuousLocal_dyadicLeftLiminf_stopped_adapted {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hm : StronglyAdapted F M)
    (hs : StronglyAdapted F (stoppedProcess M τ)) (u : ℕ → ℕ) :
    StronglyAdapted F (stoppedProcess (continuousLocal_dyadicLeftLiminf M u) τ) := by
  intro t
  let D : ℕ → Ω → ℝ := fun k => stoppedProcess (continuousLocal_globalDyadicLeft M (u k)) τ t
  have hk (k : ℕ) : StronglyMeasurable[F t] (D k) :=
    continuousLocal_globalDyadicLeft_stopped_adapted F M τ hm hs (u k) t
  have heq : stoppedProcess (continuousLocal_dyadicLeftLiminf M u) τ t=
      (fun ω => (liminf (fun k => (D k ω : EReal)) atTop).toReal) := rfl
  rw [heq]
  letI : MeasurableSpace Ω := F t
  have he (k : ℕ) : Measurable (fun ω => (D k ω : EReal)) :=
    (hk k).measurable.coe_real_ereal
  exact ((Measurable.liminf he).ereal_toReal).stronglyMeasurable

 theorem continuousLocal_source_localizer_left_stopped_adapted {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) (u : ℕ → ℕ) :
    ∃ L : SourceContinuousLocalizingSequence F P,
      (∀ n, Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) F P) ∧
      ∀ n, StronglyAdapted F (stoppedProcess (continuousLocal_dyadicLeftLiminf M u) (L.time n)) := by
  rcases hM with ⟨hm,hc,L,hL⟩
  refine ⟨L,hL,?_⟩
  intro n
  have hs : StronglyAdapted F (stoppedProcess M (L.time n)) := by
    intro t
    convert ((hL n).stronglyMeasurable t).add ((hm 0).mono (F.mono bot_le)) using 1
    funext ω
    unfold stoppedProcess
    dsimp only
    simp only [Pi.add_apply]
    ring
  exact continuousLocal_dyadicLeftLiminf_stopped_adapted F M (L.time n) hm hs u

end
end ProSto.Martingales
