import ProSto.Martingales.ContinuousLocalLocalizedClockActualQV
import ProSto.Martingales.ContinuousLocalRawClockRegularization
import ProSto.Martingales.ContinuousLocalRawStoppingMartingale

/-! An actual global intrinsic/source-QV pair assembled from the derived
localized clocks on an explicitly complete auxiliary filtration. The true
stopped compensated martingales and the global source mesh limits are
proved, not supplied as global target contracts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_global_quadratic_pair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (hF : BrownianCompleteFiltration P F) {X : ℝ≥0 → Ω → ℝ}
    (hx : IsSourceContinuousLocalMartingale F P X)
    (hxc : ∀ ω, Continuous (fun t => X t ω))
    {L : SourceContinuousLocalizingSequence F P} (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P X A ∧
      IsSourceContinuousQuadraticVariation F P X A ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, A 0 ω=0) ∧
      (∀ ω, Monotone (fun t => A t ω)) := by
  let B := continuousLocal_localizedClockLimit C
  obtain ⟨A,ha,hac,ha0,ham,he⟩ := continuousLocal_complete_raw_clock_version hF B
    (continuousLocal_localizedClockLimit_adapted C)
    (continuousLocal_localizedClockLimit_continuous C)
    (Eventually.of_forall (continuousLocal_localizedClockLimit_zero C))
    (continuousLocal_localizedClockLimit_monotone C)
  have hq : IsSourceContinuousQuadraticVariation F P X A :=
    continuousLocal_actualQV_of_indistinguishable (continuousLocal_localizedClockLimit_actualQV C) ha
      (Eventually.of_forall (fun ω t => rfl)) he
  have hbefore : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ L.time n ω →
      A t ω=C.clock n t ω := by
    filter_upwards [he,continuousLocal_localizedClockLimit_before_stop C] with ω heω hbω
    intro n t ht
    exact (heω t).symm.trans (hbω n t ht)
  let D : ℝ≥0 → Ω → ℝ := fun t ω => (X t ω-X 0 ω)^2-A t ω
  have hdAdapt : StronglyAdapted F D := by
    intro t
    exact ((hx.1 t).sub ((hx.1 0).mono (F.mono bot_le))).pow 2 |>.sub (ha t)
  have hdCont (ω : Ω) : Continuous (fun t => D t ω) :=
    ((hxc ω).sub continuous_const).pow 2 |>.sub (hac ω)
  have hd0 (ω : Ω) : D 0 ω=0 := by simp [D,ha0 ω]
  have hdLocal : IsSourceContinuousLocalMartingale F P D := by
    refine ⟨hdAdapt,Eventually.of_forall hdCont,L,?_⟩
    intro n
    have hcenter : (fun t ω => D t ω-D 0 ω)=D := by
      funext t ω
      rw [hd0]
      simp
    rw [hcenter]
    let Dn : ℝ≥0 → Ω → ℝ := fun t ω =>
      (stoppedProcess X (L.time n) t ω-stoppedProcess X (L.time n) 0 ω)^2-C.clock n t ω
    have hdnCont (ω : Ω) : Continuous (fun t => Dn t ω) :=
      ((continuousLocal_raw_stopped_continuous X hxc (L.time n) ω).sub continuous_const).pow 2 |>.sub
        (C.continuous n ω)
    have hdnStop := continuousLocal_raw_stopped_martingale P F Dn (C.compensated n) hdnCont
      (L.time n) (L.stopping n)
    apply hdnStop.congr (hdAdapt.stoppedProcess hdCont (L.stopping n))
    intro t
    filter_upwards [hbefore] with ω hω
    let s : ℝ≥0 := ENNReal.toNNReal (min (L.time n ω) (t : WithTop ℝ≥0))
    have hfin : min (L.time n ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hs : (s : WithTop ℝ≥0) ≤ L.time n ω := by
      change (ENNReal.toNNReal (min (L.time n ω) (t : WithTop ℝ≥0)) : ℝ≥0∞) ≤ _
      erw [ENNReal.coe_toNNReal hfin]
      exact min_le_left _ _
    rw [continuousLocal_stopped_cap_value,continuousLocal_stopped_cap_value]
    change Dn s ω=D s ω
    dsimp only [Dn,D]
    rw [stoppedProcess_eq_of_le hs,continuousLocal_raw_stopped_zero,hω n s hs]
  exact ⟨A,⟨hx,ha,Eventually.of_forall hac,Eventually.of_forall ha0,Eventually.of_forall ham,hdLocal⟩,
    hq,hac,ha0,ham⟩

end
end ProSto.Martingales
