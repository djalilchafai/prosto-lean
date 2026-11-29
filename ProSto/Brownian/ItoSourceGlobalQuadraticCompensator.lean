import ProSto.Brownian.ItoSourceCompactQuadraticCompensator
import ProSto.Brownian.ItoSourceGlobalFiniteEnergyProcess

/-! Actual general finite-energy Itô processes admit the genuine pathwise
quadratic energy compensator as an original-filtration martingale. All
approximations, conditional moments and L1 limits are derived from the
primitive source inputs, with no supplied bracket or locality contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_global_finite_energy_quadratic_martingale_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) :
    ∃ G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted F G ∧ Martingale G F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => G t ω)) ∧ (∀ t, MemLp (G t) 2 P) ∧
      (∀ ω, G 0 ω=0) ∧ (∀ t, (∫ ω, G t ω ∂P)=0) ∧
      (∀ t, G t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ)) ∧
      Martingale (fun t ω => (G t ω)^2-sourceItoRealEnergy H t ω) F P := by
  obtain ⟨G,hA,hM,hC,h2,h0,hmean,hI,hvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hB j H hH hc hE
  have hQA : StronglyAdapted F (fun t ω => (G t ω)^2-sourceItoRealEnergy H t ω) := by
    intro t
    exact ((hA t).measurable.pow_const 2 |>.sub (sourceItoRealEnergy_adapted F H hH t)).stronglyMeasurable
  have hQM : Martingale (fun t ω => (G t ω)^2-sourceItoRealEnergy H t ω) F P := by
    refine ⟨hQA,?_⟩
    intro s t hst
    obtain ⟨a,L,X,hL,ha,hIto,hX⟩ := itoSource_finite_energy_compact_L2_exists hB j H hH hc t (hE t)
    let R (r : ℝ≥0) := G (min r t)
    have hRA : StronglyAdapted F R := fun r => (hA (min r t)).mono (F.mono (min_le_left r t))
    have hRX (r : ℝ≥0) : R r =ᵐ[P] (fun ω => X ω (itoSourceCompactPoint t r)) := by
      have heq := itoSource_compact_limit_eval_eq_integral hB j H hH hc (hE t) a L hL ha X hX
        (min_le_right r t)
      have hp : (⟨min r t,⟨bot_le,min_le_right r t⟩⟩ : Icc (0 : ℝ≥0) t)=itoSourceCompactPoint t r := by
        apply Subtype.ext
        rfl
      rw [hp] at heq
      have heval := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint t r) :
        C(Icc (0 : ℝ≥0) t,ℝ) →L[ℝ] ℝ).coeFn_compLpL X
      rw [heq] at heval
      exact (hI (min r t)).trans heval
    have hQc := itoSource_compact_quadratic_compensator_isMartingale hB j H hH hc a L hL ha X hX R hRA hRX
    have hcond := hQc.2 s t hst
    simpa only [R,min_self,min_eq_left hst] using hcond
  exact ⟨G,hA,hM,hC,h2,h0,hmean,hI,hQM⟩

end
end ProSto.Brownian
