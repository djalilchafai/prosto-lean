import ProSto.Brownian.ItoSourceCompactMartingaleLimit

/-! Finite-horizon original-space source integral process. Primitive filtered
Brownian and adapted AE-càdlàg finite-expected-energy data yield a raw
adapted L2 martingale with AE continuous paths and the defined terminal
integral. No process/adaptation/martingale/version contract is an input.
Cross-horizon identification, deterministic Wiener identification and the
local-domain extension remain separate obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

/-- Actual finite-horizon general random-integrand integral process on the
original filtered probability space. Its raw initial value is zero, and it
agrees simultaneously in time with an actual compact continuous-path L2
limit. No completion/usualness of the original filtration is imposed. -/
theorem sourceIto_finite_energy_continuous_martingale_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ R : ℝ≥0 → Ω → ℝ, ∃ X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P,
      StronglyAdapted F R ∧ Martingale R F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => R t ω)) ∧ (∀ t, MemLp (R t) 2 P) ∧
      (∀ ω, R 0 ω=0) ∧ (∀ t, (∫ ω, R t ω ∂P)=0) ∧
      (R T =ᵐ[P] (sourceItoIntegralLp hB j H hH hc T hE : Ω → ℝ)) ∧
      ((∫ ω, (R T ω)^2 ∂P)=∫ p : ℝ × Ω,
        (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P T) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω=X ω (itoSourceCompactPoint T t)) := by
  obtain ⟨a,L,X,hL,ha,hI,hX⟩ := itoSource_finite_energy_compact_L2_exists hB j H hH hc T hE
  obtain ⟨R,hRaw,hAgree,hcont,hR2,hR0⟩ :=
    itoSource_compact_limit_adapted_continuous_version hB j a X hX
  have hM := itoSource_compact_limit_isMartingale P F hB j a X hX R hRaw hAgree
  let E : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P →L[ℝ] Lp ℝ 2 P :=
    (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T T) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P
  have hEval : Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 (E X)) := by
    have hh := E.continuous.tendsto X |>.comp hX
    simpa only [E,Function.comp_def,ItoSourceDyadicElement.compactLp_eval_any,
      ItoSourceDyadicElement.processLp_terminal] using hh
  have heq : E X=sourceItoIntegralLp hB j H hH hc T hE := tendsto_nhds_unique hEval hI
  have hterminal : R T =ᵐ[P] (sourceItoIntegralLp hB j H hH hc T hE : Ω → ℝ) := by
    have he := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T T) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL X
    change (E X : Ω → ℝ) =ᵐ[P] (fun ω => X ω (itoSourceCompactPoint T T)) at he
    rw [heq] at he
    have hRT : R T =ᵐ[P] (fun ω => X ω (itoSourceCompactPoint T T)) :=
      hAgree.mono (fun ω hω => hω T)
    exact hRT.trans he.symm
  have hmean (t : ℝ≥0) : (∫ ω, R t ω ∂P)=0 := by
    have hce := hM.2 0 t bot_le
    have hz : R 0=(fun _ : Ω => (0 : ℝ)) := funext hR0
    rw [hz] at hce
    calc
      _ = ∫ ω, P[R t | F 0] ω ∂P := (integral_condExp (F.le 0)).symm
      _ = 0 := by rw [integral_congr_ae hce]; simp
  have hvar : (∫ ω, (R T ω)^2 ∂P)=∫ p : ℝ × Ω,
      (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P T := by
    calc
      _ = ∫ ω, ((sourceItoIntegralLp hB j H hH hc T hE : Lp ℝ 2 P) ω)^2 ∂P :=
        integral_congr_ae (hterminal.fun_comp (fun x : ℝ => x^2))
      _ = _ := sourceItoIntegralLp_isometry hB j H hH hc T hE
  exact ⟨R,X,hRaw,hM,hcont,hR2,hR0,hmean,hterminal,hvar,hAgree⟩

end
end ProSto.Brownian
