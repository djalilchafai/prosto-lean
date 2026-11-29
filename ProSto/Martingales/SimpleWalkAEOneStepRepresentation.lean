import ProSto.Martingales.SimpleWalkFinitePastIntegrability

/-!
# The source two-point representation with almost-sure sign support

Source: `ch-martingales.tex:martrepr`. The auxiliary average is integrable
by the finite sign histories; no auxiliary integrability premise is assumed.
The increment and history signs need hold only almost surely, as follows
from the actual symmetric two-point laws.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem simpleWalk_ae_one_step_representation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (past : Ω → Fin n → ℝ) (Z M Mprev : Ω → ℝ)
    (hpast : Measurable past)
    (hM : Measurable[
      (inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (past ω, Z ω))] M)
    (hsigns : ∀ᵐ ω ∂μ, ∀ i, past ω i = -1 ∨ past ω i = 1)
    (hsign : ∀ᵐ ω ∂μ, Z ω = -1 ∨ Z ω = 1)
    (hZmeas : Measurable Z) (hZmean : ∫ ω, Z ω ∂μ = 0)
    (hind : Indep (MeasurableSpace.comap Z (borel ℝ)) (simpleWalkPastSigma past) μ)
    (hstep : μ[M | simpleWalkPastSigma past] =ᵐ[μ] Mprev)
    (hMi : Integrable M μ) :
    StronglyMeasurable[simpleWalkPastSigma past]
      (simpleWalkPredictableCoefficient past Z M hM) ∧
    (fun ω => M ω - Mprev ω) =ᵐ[μ]
      (fun ω => simpleWalkPredictableCoefficient past Z M hM ω * Z ω) := by
  let f := simpleWalkDoobDynkinFactor past Z M hM
  let avg : Ω → ℝ := fun ω => (f (past ω, 1) + f (past ω, -1)) / 2
  let H := simpleWalkPredictableCoefficient past Z M hM
  obtain ⟨_, hfactor, hminus, hplus⟩ := simpleWalkDoobDynkinFactor_spec past Z M hM
  have hH : StronglyMeasurable[simpleWalkPastSigma past] H :=
    ((hplus.sub hminus).div_const 2).stronglyMeasurable
  have havg : StronglyMeasurable[simpleWalkPastSigma past] avg :=
    ((hplus.add hminus).div_const 2).stronglyMeasurable
  have havgi : Integrable avg μ :=
    simpleWalk_interpolation_average_integrable μ past Z M hpast hM hsigns
  have hdec : M =ᵐ[μ] (fun ω => avg ω + H ω * Z ω) := by
    filter_upwards [hsign] with ω hω
    have hf := congrFun hfactor ω
    change M ω = avg ω + H ω * Z ω
    rw [hf]
    rcases hω with h | h <;> simp [avg, H, simpleWalkPredictableCoefficient, f, h] <;> ring
  have hprodi : Integrable (fun ω => H ω * Z ω) μ := by
    apply (hMi.sub havgi).congr
    filter_upwards [hdec] with ω hω
    change M ω - avg ω = H ω * Z ω
    linarith
  have hZi : Integrable Z μ := by
    apply Integrable.of_bound hZmeas.aestronglyMeasurable 1
    filter_upwards [hsign] with ω hω
    rcases hω with h | h <;> simp [h]
  have hzero := simple_walk_independent_increment_condExp_eq_zero μ
    (simpleWalkPastSigma past) (simpleWalkPastSigma_le past hpast) Z hZmeas hind hZmean
  have hpull := condExp_mul_of_stronglyMeasurable_left hH hprodi hZi
  have hprod : μ[(fun ω => H ω * Z ω) | simpleWalkPastSigma past] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hzero] with ω hp hz
    change μ[H * Z | simpleWalkPastSigma past] ω = 0
    rw [hp]
    change H ω * μ[Z | simpleWalkPastSigma past] ω = 0
    rw [hz, mul_zero]
  have hadd := condExp_add havgi hprodi (simpleWalkPastSigma past)
  have hCE := condExp_congr_ae (m := simpleWalkPastSigma past) hdec
  have havgCE := condExp_of_stronglyMeasurable (simpleWalkPastSigma_le past hpast) havg havgi
  refine ⟨hH, ?_⟩
  filter_upwards [hstep, hCE, hadd, hprod, hdec] with ω hstep hce hadd hprod hdec
  have ha : avg ω = Mprev ω := by
    rw [hce] at hstep
    change μ[avg + (fun ω => H ω * Z ω) | simpleWalkPastSigma past] ω = Mprev ω at hstep
    rw [hadd, havgCE] at hstep
    simpa only [Pi.add_apply, hprod, Pi.zero_apply, add_zero] using hstep
  change M ω - Mprev ω = H ω * Z ω
  linarith

end ProSto.Martingales
