import ProSto.Brownian.ItoSourceLocalSourceIdentifications

/-! French source2169–2173: the actual random-integrand Itô construction.
Finite expected energy is the L2/isometry domain. Arbitrary adapted
AE-càdlàg inputs admit the local construction without that extra premise.
The original raw integral is adapted to the original filtration; its
stopped local-martingale formulation uses an explicitly indistinguishable
continuous version and explicit null augmentation. No SDE result follows
from this construction. Deterministic Wiener and H=B identifications are
proved in the imported source-identification module. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma sourceItoLocalIntegral_elementary_completion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T),
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T] (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) ∧
        Tendsto (fun n => (a n).integralLp hB j) atTop
          (𝓝 ((sourceItoLocalIntegral_memLp hB j H hH hc T hE).toLp (sourceItoLocalIntegral hB j H hH hc T))) := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  have he : (sourceItoLocalIntegral_memLp hB j H hH hc T hE).toLp (sourceItoLocalIntegral hB j H hH hc T)=
      sourceItoIntegralLp hB j H hH hc T hE :=
    Lp.ext ((sourceItoLocalIntegral_memLp hB j H hH hc T hE).coeFn_toLp.trans
      (sourceItoLocalIntegral_horizon_class hB j H hH hc T hE))
  exact ⟨a,L,hL,ha,he.symm ▸ hI⟩

theorem sourceIto_general_random_integrand_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    let I := sourceItoLocalIntegral hB j H hH hc
    StronglyAdapted F I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
      (∀ ω, I 0 ω=0) ∧
      (∀ (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞),
        MemLp (I T) 2 P ∧ I T =ᵐ[P] (sourceItoIntegralLp hB j H hH hc T hE : Ω → ℝ) ∧
        (∫ ω, (I T ω)^2 ∂P)=∫ p : ℝ × Ω, (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P T) ∧
      (ItoSourceLocallyFiniteExpectedEnergy P H → Martingale I F P) ∧
      (∀ (R : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ => P {ω | ε ≤ pathSupremum (B := fun t ω =>
          |(sourceItoLocalCutoffFamily hB j H hH hc).process n t ω-I t ω|) R ω}) atTop (𝓝 0)) ∧
      (∃ A G : ℝ≥0 → Ω → ℝ,
        StronglyAdapted (brownianNullAugmentedFiltration P F) A ∧
        (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, Monotone (fun t => A t ω)) ∧
        (∀ ω, A 0 ω=0) ∧
        (∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (A t ω)=sourceItoLocalEnergy H t ω) ∧
        StronglyAdapted (brownianNullAugmentedFiltration P F) G ∧
        (∀ ω, Continuous (fun t => G t ω)) ∧ (∀ ω, G 0 ω=0) ∧
        (∀ᵐ ω ∂P, ∀ t, G t ω=I t ω) ∧
        (∀ n, IsStoppingTime (brownianNullAugmentedFiltration P F) (sourceItoEnergyLocalizer A n)) ∧
        (∀ ω, Monotone (fun n => sourceItoEnergyLocalizer A n ω)) ∧
        (∀ ω, Tendsto (fun n => sourceItoEnergyLocalizer A n ω) atTop (𝓝 ∞)) ∧
        (∀ n, Martingale (MeasureTheory.stoppedProcess G (sourceItoEnergyLocalizer A n))
          (brownianNullAugmentedFiltration P F) P) ∧
        (∀ n ω, sourceItoEnergyLocalizer A n ω ≤ (((n : ℝ≥0)+1) : ℝ≥0∞))) := by
  refine ⟨sourceItoLocalIntegral_adapted hB j H hH hc,sourceItoLocalIntegral_continuous_ae hB j H hH hc,
    sourceItoLocalIntegral_zero hB j H hH hc,?_,sourceItoLocalIntegral_martingale hB j H hH hc,
    ?_,sourceItoLocalIntegral_local_martingale_version hB j H hH hc⟩
  · intro T hE
    exact ⟨sourceItoLocalIntegral_memLp hB j H hH hc T hE,
      sourceItoLocalIntegral_horizon_class hB j H hH hc T hE,
      sourceItoLocalIntegral_isometry hB j H hH hc T hE⟩
  · intro R ε hε
    exact sourceItoLocalIntegral_ucp hB j H hH hc R hε

end
end ProSto.Brownian
