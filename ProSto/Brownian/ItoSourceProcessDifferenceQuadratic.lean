import ProSto.Brownian.ItoSourceCompletedLinearity
import ProSto.Brownian.ItoSourceGlobalQuadraticCompensator

/-! Raw energy-clock properties and quadratic compensation for differences
of actual completed source integral processes. The comparison hypotheses
are explicit interfaces of constructed processes, derived at source
endpoints from primitive inputs, not new source assumptions. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma sourceItoRealEnergy_zero (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : sourceItoRealEnergy H 0 ω=0 := by
  simp [sourceItoRealEnergy,sourceItoLocalEnergy_zero]

lemma sourceItoRealEnergy_monotone_ae (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, Monotone (fun t => sourceItoRealEnergy H t ω) := by
  filter_upwards [sourceItoLocalEnergy_source_ae P H hc] with ω hω s t hst
  exact ENNReal.toReal_mono (hω t).2.ne (sourceItoLocalEnergy_monotone H ω hst)

lemma sourceItoRealEnergy_continuous_ae (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => sourceItoRealEnergy H t ω) := by
  filter_upwards [hc] with ω hω
  have he : (fun t => sourceItoRealEnergy H t ω) =
      (fun t : ℝ≥0 => ∫ r in Ioc 0 (t : ℝ), (H (Real.toNNReal r) ω)^2) :=
    funext (sourceItoRealEnergy_eq_integral H ω hω)
  rw [he]
  exact itoSource_cadlag_real_energy_continuous (fun t => H t ω) hω

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceIto_completed_process_quadratic_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hE : ItoSourceLocallyFiniteExpectedEnergy P H)
    (M : ℝ≥0 → Ω → ℝ) (hMA : StronglyAdapted F M)
    (hMI : ∀ t, M t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ)) :
    Martingale M F P ∧ Martingale (fun t ω => (M t ω)^2-sourceItoRealEnergy H t ω) F P := by
  obtain ⟨J,hJA,hJMart,hJC,hJ2,hJ0,hJmean,hJI,hJQ⟩ :=
    sourceIto_global_finite_energy_quadratic_martingale_exists hB j H hH hc hE
  have hJM (t : ℝ≥0) : J t =ᵐ[P] M t := (hJI t).trans (hMI t).symm
  refine ⟨hJMart.congr hMA hJM,?_⟩
  have hQA : StronglyAdapted F (fun t ω => (M t ω)^2-sourceItoRealEnergy H t ω) :=
    fun t => ((hMA t).measurable.pow_const 2 |>.sub (sourceItoRealEnergy_adapted F H hH t)).stronglyMeasurable
  apply hJQ.congr hQA
  intro t
  filter_upwards [hJM t] with ω hω
  rw [hω]

lemma sourceIto_completed_process_difference_quadratic
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (hKE : ItoSourceLocallyFiniteExpectedEnergy P K)
    (M N : ℝ≥0 → Ω → ℝ) (hMA : StronglyAdapted F M) (hNA : StronglyAdapted F N)
    (hMI : ∀ t, M t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ))
    (hNI : ∀ t, N t =ᵐ[P] (sourceItoIntegralLp hB j K hK hkc t (hKE t) : Ω → ℝ)) :
    Martingale (fun t ω => M t ω-N t ω) F P ∧
      Martingale (fun t ω => (M t ω-N t ω)^2-sourceItoRealEnergy (sourceItoDifference H K) t ω) F P := by
  let hDA := sourceItoDifference_adapted H K hH hK
  let hDC := sourceItoDifference_cadlag H K hc hkc
  let hDE : ItoSourceLocallyFiniteExpectedEnergy P (sourceItoDifference H K) :=
    fun t => sourceItoDifference_expectedEnergy_finite H K hH hK hc hkc t (hE t) (hKE t)
  have hDI (t : ℝ≥0) : (fun ω => M t ω-N t ω) =ᵐ[P]
      (sourceItoIntegralLp hB j (sourceItoDifference H K) hDA hDC t (hDE t) : Ω → ℝ) := by
    rw [sourceItoIntegralLp_sub hB j H K hH hK hc hkc t (hE t) (hKE t)]
    filter_upwards [hMI t,hNI t,Lp.coeFn_sub (sourceItoIntegralLp hB j H hH hc t (hE t))
      (sourceItoIntegralLp hB j K hK hkc t (hKE t))] with ω hm hn hsub
    rw [hsub]
    change M t ω-N t ω=(sourceItoIntegralLp hB j H hH hc t (hE t) : Lp ℝ 2 P) ω-
      (sourceItoIntegralLp hB j K hK hkc t (hKE t) : Lp ℝ 2 P) ω
    rw [hm,hn]
  exact sourceIto_completed_process_quadratic_martingale hB j _ hDA hDC hDE _
    (fun t => (hMA t).sub (hNA t)) hDI

end
end ProSto.Brownian
