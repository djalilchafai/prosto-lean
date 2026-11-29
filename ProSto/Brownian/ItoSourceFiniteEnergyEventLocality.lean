import ProSto.Brownian.ItoSourceLocalIntegral

/-! Input time-AE equality on an event gives actual stochastic locality
of completed finite-energy continuous processes. The event need not be
initially measurable, and no desired output locality is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_finite_energy_event_locality
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (hKE : ItoSourceLocallyFiniteExpectedEnergy P K)
    (M N : ℝ≥0 → Ω → ℝ) (hMA : StronglyAdapted F M) (hNA : StronglyAdapted F N)
    (hMC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNC : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hN0 : ∀ ω, N 0 ω=0)
    (hMI : ∀ t, M t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ))
    (hNI : ∀ t, N t =ᵐ[P] (sourceItoIntegralLp hB j K hK hkc t (hKE t) : Ω → ℝ))
    (C : Set Ω) (R : ℝ≥0)
    (hInput : ∀ᵐ ω ∂P, ω ∈ C →
      (fun r : ℝ => H (Real.toNNReal r) ω) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (R : ℝ))]
        (fun r => K (Real.toNNReal r) ω)) :
    ∀ᵐ ω ∂P, ω ∈ C → ∀ t : ℝ≥0, t ≤ R → M t ω=N t ω := by
  let D := sourceItoDifference H K
  let hDA := sourceItoDifference_adapted H K hH hK
  let hDC := sourceItoDifference_cadlag H K hc hkc
  have hQ := sourceIto_completed_process_difference_quadratic hB j H K hH hK hc hkc hE hKE
    M N hMA hNA hMI hNI
  have hDiffC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω-N t ω) := by
    filter_upwards [hMC,hNC] with ω hm hn
    exact hm.sub hn
  have hA : StronglyAdapted F (sourceItoRealEnergy D) :=
    fun t => (sourceItoRealEnergy_adapted F D hDA t).stronglyMeasurable
  have hzero (ω : Ω) : M 0 ω-N 0 ω=0 := by rw [hM0,hN0,sub_self]
  have hEnergy : ∀ᵐ ω ∂P, ω ∈ C → sourceItoRealEnergy D R ω=0 := by
    filter_upwards [hInput,hDC] with ω hω hcad hmem
    unfold sourceItoRealEnergy
    rw [sourceItoLocalEnergy_eq_pathwiseEnergy D ω hcad R]
    have he : (fun r : ℝ => ENNReal.ofReal ((D (Real.toNNReal r) ω)^2))
        =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (R : ℝ))] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hω hmem] with r hr
      change ENNReal.ofReal ((H (Real.toNNReal r) ω-K (Real.toNNReal r) ω)^2)=0
      rw [hr,sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero]
    rw [itoSourcePathwiseEnergy,lintegral_congr_ae he,lintegral_zero,ENNReal.toReal_zero]
  have hloc := itoSource_quadratic_zero_energy_locality P F (fun t ω => M t ω-N t ω)
    (sourceItoRealEnergy D) hQ.1 hA hQ.2 hDiffC (sourceItoRealEnergy_continuous_ae P D hDC)
    (sourceItoRealEnergy_monotone_ae P D hDC) hzero (sourceItoRealEnergy_zero D)
    {ω | ω ∈ C ∧ sourceItoRealEnergy D R ω=0} R (fun ω hω => hω.2)
  filter_upwards [hEnergy,hloc] with ω he hl hmem t ht
  exact sub_eq_zero.mp (hl ⟨hmem,he hmem⟩ t ht)

end
end ProSto.Brownian
