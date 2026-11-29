import ProSto.Brownian.ItoSourceNestedHorizonEnergy
import ProSto.Brownian.ItoSourceFiniteEnergyContinuousMartingale

/-! The actual compact continuous completion at horizon T evaluates to the
same source integral constructed separately at every smaller horizon S.
The identity is derived through stopped elementary interval families. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_compact_limit_eval_eq_integral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {T : ℝ≥0}
    (hE : itoSourceExpectedEnergy P H T < ∞)
    (a : ℕ → ItoSourceDyadicElement P F T)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2))
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L))
    (X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P)
    (hX : Tendsto (fun n => (a n).compactLp hB j) atTop (𝓝 X))
    {S : ℝ≥0} (hST : S ≤ T) :
    (ContinuousMap.evalCLM ℝ (⟨S,⟨bot_le,hST⟩⟩ : Icc (0 : ℝ≥0) T) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P X =
    sourceItoIntegralLp hB j H hH hc S
      (itoSourceExpectedEnergy_finite_mono H (fun t => (hH t).mono (F.le t) le_rfl) hc hST hE) := by
  have hHm (t : ℝ≥0) : Measurable (H t) := (hH t).mono (F.le t) le_rfl
  let hES := itoSourceExpectedEnergy_finite_mono H hHm hc hST hE
  let E : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P →L[ℝ] Lp ℝ 2 P :=
    (ContinuousMap.evalCLM ℝ (⟨S,⟨bot_le,hST⟩⟩ : Icc (0 : ℝ≥0) T) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P
  have hEval : Tendsto (fun n => (a n).processLp hB j S) atTop (𝓝 (E X)) := by
    have hh := E.continuous.tendsto X |>.comp hX
    simpa only [E,Function.comp_def,ItoSourceDyadicElement.compactLp_eval] using hh
  have hag := ItoSourceDyadicElement.globalTimeLp_tendsto a H hHm hc hE L hL ha
  have hstop := ItoSourceDyadicElement.stopped_globalTimeLp_tendsto a H hHm hc hST hE hag
  obtain ⟨b,M,hM,hb,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc S hES
  have hbg := ItoSourceDyadicElement.globalTimeLp_tendsto b H hHm hc hES M hM hb
  have he (n : ℕ) : edist ((a n).processLp hB j S) ((b n).integralLp hB j) =
      edist ((a n).intervalFamily.stopped S).globalTimeLp (b n).globalTimeLp := by
    rw [← (a n).stopped_intervalFamily_integralLp hB j S,
      ← (b n).intervalFamily_integralLp hB j,
      ItoSourceIntervalFamily.integralLp_edist,(b n).intervalFamily_globalTimeLp]
  have hleft := hEval.edist hI
  have hright := hstop.edist hbg
  simp only [edist_self] at hright
  have hfun : (fun n => edist ((a n).processLp hB j S) ((b n).integralLp hB j)) =
      (fun n => edist ((a n).intervalFamily.stopped S).globalTimeLp (b n).globalTimeLp) := funext he
  rw [hfun] at hleft
  exact edist_eq_zero.mp (tendsto_nhds_unique hleft hright)

/-- A finite-horizon continuous original-space martingale can be chosen
whose every fixed-time value is the separately completed integral at the
corresponding smaller horizon. The simultaneous continuous-path version
is retained; no joint-in-time equality to arbitrary Lp representatives is
asserted. -/
theorem sourceIto_finite_energy_horizon_consistent_martingale_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ R : ℝ≥0 → Ω → ℝ, ∃ X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P,
      StronglyAdapted F R ∧ Martingale R F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => R t ω)) ∧ (∀ t, MemLp (R t) 2 P) ∧
      (∀ ω, R 0 ω=0) ∧
      (∀ (S : ℝ≥0) (hST : S ≤ T), R S =ᵐ[P]
        (sourceItoIntegralLp hB j H hH hc S
          (itoSourceExpectedEnergy_finite_mono H (fun t => (hH t).mono (F.le t) le_rfl) hc hST hE) : Ω → ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω=X ω (itoSourceCompactPoint T t)) := by
  obtain ⟨a,L,X,hL,ha,hI,hX⟩ := itoSource_finite_energy_compact_L2_exists hB j H hH hc T hE
  obtain ⟨R,hRaw,hAgree,hcont,hR2,hR0⟩ :=
    itoSource_compact_limit_adapted_continuous_version hB j a X hX
  have hM := itoSource_compact_limit_isMartingale P F hB j a X hX R hRaw hAgree
  refine ⟨R,X,hRaw,hM,hcont,hR2,hR0,?_,hAgree⟩
  intro S hST
  have heq := itoSource_compact_limit_eval_eq_integral hB j H hH hc hE a L hL ha X hX hST
  let s : Icc (0 : ℝ≥0) T := ⟨S,⟨bot_le,hST⟩⟩
  have he := (ContinuousMap.evalCLM ℝ s : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL X
  rw [heq] at he
  have hS : itoSourceCompactPoint T S=s := by
    apply Subtype.ext
    change min S T=S
    exact min_eq_left hST
  have hRS : R S =ᵐ[P] (fun ω => X ω s) := by
    filter_upwards [hAgree] with ω hω
    have hh := hω S
    rw [hS] at hh
    exact hh
  exact hRS.trans he.symm

end
end ProSto.Brownian
