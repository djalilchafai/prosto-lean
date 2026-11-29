import ProSto.Brownian.ItoSourceL2CompletionUniqueness

/-! A defined original-space finite-energy Itô L2 random variable, obtained
from actual elementary sums. Its approximation and independence properties
are proved; local domains and continuous process versions remain separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞)

include hH hc hE

private theorem itoSourceFiniteEnergy_integral_witness :
    ∃ I : Lp ℝ 2 P, ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T),
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
          (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) ∧
        Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I) := by
  obtain ⟨a,L,I,hL,ha,hI⟩ := itoSource_finite_energy_L2_integral_exists hB j H hH hc T hE
  exact ⟨I,a,L,hL,ha,hI⟩

/-- The finite-horizon random Itô integral as an actual original-space L2
class. The definition is from the proved elementary completion existence. -/
def sourceItoIntegralLp : Lp ℝ 2 P :=
  (itoSourceFiniteEnergy_integral_witness hB j H hH hc T hE).choose

theorem sourceItoIntegralLp_approximation :
    ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T),
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
          (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) ∧
        Tendsto (fun n => (a n).integralLp hB j) atTop
          (𝓝 (sourceItoIntegralLp hB j H hH hc T hE)) :=
  (itoSourceFiniteEnergy_integral_witness hB j H hH hc T hE).choose_spec

/-- All actual dyadic L2 approximating sequences yield the same defined
integral. No representation, mesh or truncation choices remain in the law. -/
theorem sourceItoIntegralLp_unique
    (a : ℕ → ItoSourceDyadicElement P F T)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T)) (I : Lp ℝ 2 P)
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2))
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L))
    (hI : Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I)) :
    I=sourceItoIntegralLp hB j H hH hc T hE := by
  obtain ⟨b,M,hM,hb,hJ⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  have hLM : L=M := Lp.ext (hL.trans hM.symm)
  subst M
  exact itoSourceDyadicIntegral_limit_unique hB j a b L I _ ha hb hI hJ

/-- The L2 distance between completed integrals is exactly the distance
between their actual original time×probability integrands. -/
theorem sourceItoIntegralLp_edist
    (K : ℝ≥0 → Ω → ℝ) (hK : Adapted F K)
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (hKE : itoSourceExpectedEnergy P K T < ∞) :
    edist (sourceItoIntegralLp hB j H hH hc T hE) (sourceItoIntegralLp hB j K hK hkc T hKE)=
      eLpNorm (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2-K (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T) := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  obtain ⟨b,M,hM,hb,hJ⟩ := sourceItoIntegralLp_approximation hB j K hK hkc T hKE
  rw [itoSourceDyadicIntegral_limit_edist hB j a b L M _ _ ha hb hI hJ,Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [hL,hM] with p hp hq
  simp only [Pi.sub_apply,hp,hq]

end
end ProSto.Brownian
