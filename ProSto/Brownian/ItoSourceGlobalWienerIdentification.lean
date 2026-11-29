import ProSto.Brownian.ItoSourceGlobalFiniteEnergyProcess
import ProSto.Brownian.ItoSourceCompletedWienerIdentification

/-! Simultaneous continuous-version uniqueness and actual all-time Wiener
identification on the deterministic càdlàg source domain. The general
random-integrand global theorem uses locally finite expected energy;
pathwise localization remains a separate obligation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma sourceIto_global_continuous_unique
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H)
    (R S : ℝ≥0 → Ω → ℝ)
    (hR : ∀ᵐ ω ∂P, Continuous (fun t => R t ω))
    (hS : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (hRI : ∀ t, R t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ))
    (hSI : ∀ t, S t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, R t ω=S t ω :=
  itoSource_continuous_indistinguishable P R S hR hS (fun t => (hRI t).trans (hSI t).symm)

/-- Every deterministic càdlàg source integrand has an actual all-time
adapted continuous martingale whose fixed-time classes are exactly the
accepted Wiener integrals of its actual finite-horizon time functions. -/
theorem sourceIto_global_deterministic_cadlag_Wiener_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) (j : Fin d)
    (h : ℝ≥0 → ℝ) (hc : IsCadlag h) :
    let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
    ∃ G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted F G ∧ Martingale G F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => G t ω)) ∧ (∀ t, MemLp (G t) 2 P) ∧
      (∀ ω, G 0 ω=0) ∧ (∀ t, (∫ ω, G t ω ∂P)=0) ∧
      (∀ t, G t =ᵐ[P]
        (sourceWienerIntegral P (fun t ω => B t ω j) hscalar (sourceItoDeterministicTimeVector h hc t) : Ω → ℝ)) := by
  let hS := sourceItoFromZeroBrownian hB
  let HD : ℝ≥0 → Ω → ℝ := sourceItoDeterministicProcess h
  let hD := sourceItoDeterministicProcess_adapted F h
  let hDc := sourceItoDeterministicProcess_cadlag P h hc
  let hDE : ItoSourceLocallyFiniteExpectedEnergy P HD := sourceItoDeterministicProcess_finite_energy P h hc
  obtain ⟨G,hA,hM,hC,h2,h0,hmean,hI,hvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hS j HD hD hDc hDE
  refine ⟨G,hA,hM,hC,h2,h0,hmean,?_⟩
  intro t
  have he := hI t
  rw [sourceIto_deterministic_cadlag_Wiener hB j h hc t] at he
  exact he

end
end ProSto.Brownian
