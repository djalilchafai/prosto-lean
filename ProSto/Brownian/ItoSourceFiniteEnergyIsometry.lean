import ProSto.Brownian.ItoSourceFiniteEnergyIntegral

/-! The defined finite-energy integral has the actual original-space Itô
isometry. The zero elementary process supplies the normalization, rather
than an assumed zero value or assumed completed isometry. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def zero : ItoSourceDyadicElement P F T where
  level := 0
  coefficient := fun _ _ => 0
  measurable := fun _ => measurable_const
  memLp := fun _ => memLp_const 0

lemma zero_timeLp : (zero : ItoSourceDyadicElement P F T).timeLp=0 := by
  apply Lp.ext
  filter_upwards [(zero : ItoSourceDyadicElement P F T).integrand_memLp.coeFn_toLp,
    Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := itoSourceTimeProbability P T)] with p hp hz
  change (zero : ItoSourceDyadicElement P F T).timeLp p =
    (zero : ItoSourceDyadicElement P F T).integrand p at hp
  rw [hz,hp]
  simp [integrand,zero,itoSourceElementaryCadlagIntegrand]

lemma zero_integralLp {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) :
    (zero : ItoSourceDyadicElement P F T).integralLp hB j=0 := by
  apply Lp.ext
  filter_upwards [((zero : ItoSourceDyadicElement P F T).sum_memLp hB j).coeFn_toLp,
    Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := P)] with ω hp hz
  change (zero : ItoSourceDyadicElement P F T).integralLp hB j ω =
    (zero : ItoSourceDyadicElement P F T).sum (B := B) j ω at hp
  rw [hz,hp]
  simp [sum,zero,itoSourceElementarySum]
end ItoSourceDyadicElement

lemma itoSource_Lp_square_integral {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (X : Lp ℝ 2 μ) : (∫ x, (X x)^2 ∂μ)=‖X‖^2 := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
    (L2.inner_def (𝕜 := ℝ) X X).symm

/-- Actual completed Itô isometry on the finite-expected-energy domain.
Both sides are ordinary integrals on the original probability/product
measures; no isometry or variance formula is a primitive premise. -/
theorem sourceItoIntegralLp_isometry
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    (∫ ω, ((sourceItoIntegralLp hB j H hH hc T hE : Lp ℝ 2 P) ω)^2 ∂P)=
      ∫ p : ℝ × Ω, (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P T := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  let b : ℕ → ItoSourceDyadicElement P F T := fun _ => ItoSourceDyadicElement.zero
  have hb : Tendsto (fun n => (b n).timeLp) atTop (𝓝 0) := by
    simpa only [b,ItoSourceDyadicElement.zero_timeLp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (itoSourceTimeProbability P T))) atTop (𝓝 0))
  have hJ : Tendsto (fun n => (b n).integralLp hB j) atTop (𝓝 0) := by
    simpa only [b,ItoSourceDyadicElement.zero_integralLp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 P)) atTop (𝓝 0))
  have hed := itoSourceDyadicIntegral_limit_edist hB j a b L 0 _ 0 ha hb hI hJ
  have hn : ‖sourceItoIntegralLp hB j H hH hc T hE‖=‖L‖ := by
    simpa using congrArg ENNReal.toReal hed
  rw [itoSource_Lp_square_integral,hn,← itoSource_Lp_square_integral]
  exact integral_congr_ae (hL.fun_comp (fun x : ℝ => x^2))

/-- The completed integral depends on the actual time×probability class,
not on raw deterministic endpoint values or a chosen representation. -/
theorem sourceItoIntegralLp_ae_congr
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) (hKE : itoSourceExpectedEnergy P K T < ∞)
    (hHK : (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) =ᵐ[itoSourceTimeProbability P T]
      (fun p => K (Real.toNNReal p.1) p.2)) :
    sourceItoIntegralLp hB j H hH hc T hE=sourceItoIntegralLp hB j K hK hkc T hKE := by
  apply edist_eq_zero.mp
  rw [sourceItoIntegralLp_edist hB j H hH hc T hE K hK hkc hKE]
  have he : (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2-K (Real.toNNReal p.1) p.2)
      =ᵐ[itoSourceTimeProbability P T] (fun _ => (0 : ℝ)) := by
    filter_upwards [hHK] with p hp
    exact sub_eq_zero.mpr hp
  rw [eLpNorm_congr_ae he,
    show (fun _ : ℝ × Ω => (0 : ℝ))=(0 : ℝ × Ω → ℝ) from rfl,eLpNorm_zero]

/-- The actual defined integral at zero horizon is zero. -/
theorem sourceItoIntegralLp_zero_horizon
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : itoSourceExpectedEnergy P H 0 < ∞) :
    sourceItoIntegralLp hB j H hH hc 0 hE=0 := by
  apply norm_eq_zero.mp
  have he := sourceItoIntegralLp_isometry hB j H hH hc 0 hE
  rw [itoSource_Lp_square_integral] at he
  simp only [itoSourceTimeProbability,NNReal.coe_zero,Ioc_self,
    Measure.restrict_empty,Measure.zero_prod,integral_zero_measure] at he
  exact sq_eq_zero_iff.mp he

end
end ProSto.Brownian
