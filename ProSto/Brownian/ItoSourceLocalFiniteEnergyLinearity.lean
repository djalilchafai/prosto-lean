import ProSto.Brownian.ItoSourceLocalInputEquivalence
import ProSto.Brownian.ItoSourceLocalHorizonCompatibility

/-! Derived source-domain closure and finite-expected-energy comparison
lemmas for the actual chosen local integral. The unrestricted local
linearity theorem will derive localization rather than assume it. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoSum_adapted (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K) :
    Adapted F (sourceItoSum H K) := by
  intro t
  convert (hH t).add (hK t) using 1
  funext ω
  exact sourceItoSum_apply H K t ω

lemma sourceItoSum_cadlag (H K : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoSum H K t ω) := by
  filter_upwards [hc,hkc] with ω hh hk
  have he : (fun t => sourceItoSum H K t ω)=(fun t => H t ω+K t ω) :=
    funext (fun t => sourceItoSum_apply H K t ω)
  rw [he]
  exact hh.add hk

lemma sourceItoSum_expectedEnergy_finite (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) (hKE : itoSourceExpectedEnergy P K T < ∞) :
    itoSourceExpectedEnergy P (sourceItoSum H K) T < ∞ :=
  sourceItoDifference_expectedEnergy_finite H (sourceItoScaledProcess (-1) K) hH
    (sourceItoScaledProcess_adapted (-1) K hK) hc (sourceItoScaledProcess_cadlag (-1) K hkc) T hE
    (sourceItoScaledProcess_expectedEnergy_finite (-1) K hK hkc T hKE)

lemma sourceItoLocalIntegral_add_finite_energy
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (hKE : ItoSourceLocallyFiniteExpectedEnergy P K) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      sourceItoLocalIntegral hB j (sourceItoSum H K) (sourceItoSum_adapted H K hH hK)
        (sourceItoSum_cadlag H K hc hkc) t ω=
      sourceItoLocalIntegral hB j H hH hc t ω+sourceItoLocalIntegral hB j K hK hkc t ω := by
  let hSA := sourceItoSum_adapted H K hH hK
  let hSC := sourceItoSum_cadlag H K hc hkc
  have hSE (t : ℝ≥0) := sourceItoSum_expectedEnergy_finite H K hH hK hc hkc t (hE t) (hKE t)
  apply itoSource_continuous_indistinguishable P _ _
    (sourceItoLocalIntegral_continuous_ae hB j _ hSA hSC)
  · filter_upwards [sourceItoLocalIntegral_continuous_ae hB j H hH hc,
      sourceItoLocalIntegral_continuous_ae hB j K hK hkc] with ω hh hk
    exact hh.add hk
  · intro t
    have he := sourceItoLocalIntegral_horizon_class hB j _ hSA hSC t (hSE t)
    rw [sourceItoIntegralLp_add hB j H K hH hK hc hkc t (hE t) (hKE t)] at he
    filter_upwards [he,sourceItoLocalIntegral_horizon_class hB j H hH hc t (hE t),
      sourceItoLocalIntegral_horizon_class hB j K hK hkc t (hKE t),
      Lp.coeFn_add (sourceItoIntegralLp hB j H hH hc t (hE t))
        (sourceItoIntegralLp hB j K hK hkc t (hKE t))] with ω hs hh hk hsum
    rw [hs,hsum]
    simp only [Pi.add_apply]
    rw [hh,hk]

lemma sourceItoLocalIntegral_smul_finite_energy
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) (r : ℝ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      sourceItoLocalIntegral hB j (sourceItoScaledProcess r H) (sourceItoScaledProcess_adapted r H hH)
        (sourceItoScaledProcess_cadlag r H hc) t ω=r*sourceItoLocalIntegral hB j H hH hc t ω := by
  let hSA := sourceItoScaledProcess_adapted r H hH
  let hSC := sourceItoScaledProcess_cadlag r H hc
  have hSE (t : ℝ≥0) := sourceItoScaledProcess_expectedEnergy_finite r H hH hc t (hE t)
  apply itoSource_continuous_indistinguishable P _ _
    (sourceItoLocalIntegral_continuous_ae hB j _ hSA hSC)
  · exact (sourceItoLocalIntegral_continuous_ae hB j H hH hc).mono (fun ω hh => continuous_const.mul hh)
  · intro t
    have he := sourceItoLocalIntegral_horizon_class hB j _ hSA hSC t (hSE t)
    rw [sourceItoIntegralLp_smul hB j r H hH hc t (hE t)] at he
    filter_upwards [he,sourceItoLocalIntegral_horizon_class hB j H hH hc t (hE t),
      Lp.coeFn_smul r (sourceItoIntegralLp hB j H hH hc t (hE t))] with ω hs hh hsmul
    rw [hs,hsmul]
    change r*_ = r*_
    rw [hh]

end
end ProSto.Brownian
