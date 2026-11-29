import ProSto.Brownian.ItoSourceLocalMartingaleVersion

/-! The chosen actual local integral, with original-filtration adaptation,
continuous-path and localization properties. Choice of the auxiliary
canonical cutoff family does not change its indistinguishability class. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def sourceItoLocalCutoffFamily (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) : SourceItoCutoffFamily hB j H hH hc :=
  Classical.choice (sourceItoCutoffFamily_exists hB j H hH hc)

def sourceItoLocalIntegral (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) : ℝ≥0 → Ω → ℝ :=
  (sourceItoLocalCutoffFamily hB j H hH hc).localProcess

lemma sourceItoLocalIntegral_adapted (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    StronglyAdapted F (sourceItoLocalIntegral hB j H hH hc) :=
  (sourceItoLocalCutoffFamily hB j H hH hc).localProcess_adapted

lemma sourceItoLocalIntegral_continuous_ae (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => sourceItoLocalIntegral hB j H hH hc t ω) :=
  (sourceItoLocalCutoffFamily hB j H hH hc).localProcess_continuous_ae

lemma sourceItoLocalIntegral_zero (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (ω : Ω) :
    sourceItoLocalIntegral hB j H hH hc 0 ω=0 :=
  (sourceItoLocalCutoffFamily hB j H hH hc).localProcess_zero ω

lemma sourceItoLocalIntegral_ucp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ε ≤ pathSupremum (B := fun t ω =>
      |(sourceItoLocalCutoffFamily hB j H hH hc).process n t ω-sourceItoLocalIntegral hB j H hH hc t ω|) R ω})
      atTop (𝓝 0) := (sourceItoLocalCutoffFamily hB j H hH hc).localProcess_ucp R hε

lemma sourceItoLocalIntegral_global_class (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (t : ℝ≥0) :
    sourceItoLocalIntegral hB j H hH hc t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ) :=
  (sourceItoLocalCutoffFamily hB j H hH hc).localProcess_integral hE t

lemma sourceItoLocalIntegral_local_martingale_version
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ A G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (brownianNullAugmentedFiltration P F) A ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, Monotone (fun t => A t ω)) ∧
      (∀ ω, A 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (A t ω)=sourceItoLocalEnergy H t ω) ∧
      StronglyAdapted (brownianNullAugmentedFiltration P F) G ∧
      (∀ ω, Continuous (fun t => G t ω)) ∧ (∀ ω, G 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, G t ω=sourceItoLocalIntegral hB j H hH hc t ω) ∧
      (∀ n, IsStoppingTime (brownianNullAugmentedFiltration P F) (sourceItoEnergyLocalizer A n)) ∧
      (∀ ω, Monotone (fun n => sourceItoEnergyLocalizer A n ω)) ∧
      (∀ ω, Tendsto (fun n => sourceItoEnergyLocalizer A n ω) atTop (𝓝 ∞)) ∧
      (∀ n, Martingale (MeasureTheory.stoppedProcess G (sourceItoEnergyLocalizer A n))
        (brownianNullAugmentedFiltration P F) P) ∧
      (∀ n ω, sourceItoEnergyLocalizer A n ω ≤ (((n : ℝ≥0)+1) : ℝ≥0∞)) := by
  obtain ⟨J,A,G,hAA,hAC,hAM,hA0,hAe,hGA,hGC,hG0,hGe,hStop,hMono,hTop,hMart,hBound⟩ :=
    sourceIto_local_martingale_version_exists hB j H hH hc
  refine ⟨A,G,hAA,hAC,hAM,hA0,hAe,hGA,hGC,hG0,?_,hStop,hMono,hTop,hMart,hBound⟩
  filter_upwards [hGe,J.localProcess_indistinguishable (sourceItoLocalCutoffFamily hB j H hH hc)]
    with ω hω he t
  exact (hω t).trans (he t)

end
end ProSto.Brownian
