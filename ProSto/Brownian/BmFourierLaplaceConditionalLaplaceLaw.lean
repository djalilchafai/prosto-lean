import ProSto.Brownian.BmFourierLaplaceSourceEventTests
import ProSto.Brownian.BmFourierLaplaceVectorUniqueness

/-! Reverse Laplace-test implication: use bounded past indicators, identify
each normalized conditional scalar law, then the actual vector law. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_conditional_laplace_restricted_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D) (v : ℝ≥0)
    (hint : ∀ freq : Fin d → ℝ, Integrable (fun ω => Real.exp (sourceBrownianDot freq (D ω))) P)
    (hCE : ∀ freq : Fin d → ℝ,
      P[(fun ω => Real.exp (sourceBrownianDot freq (D ω))) | m] =ᵐ[P]
        fun _ => Real.exp ((v : ℝ)*sourceBrownianFrequencySquare freq/2))
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    letI : MeasurableSpace Ω := mΩ
    (P.restrict A).map D = P A • sourceBrownianGaussian d v := by
  letI : MeasurableSpace Ω := mΩ
  by_cases hp : P A=0
  · rw [Measure.restrict_eq_zero.mpr hp, Measure.map_zero, hp, zero_smul]
  let Q := ProbabilityTheory.cond P A
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hp
  have hQ : Q.map D = sourceBrownianGaussian d v := by
    apply source_vector_law_eq_of_dot_laws
    intro freq
    have hg : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
    have hl : HasLaw (fun ω => sourceBrownianDot freq (D ω))
        (gaussianReal 0 ((v : ℝ)*sourceBrownianFrequencySquare freq).toNNReal) Q := by
      apply source_gaussian_law_of_mgf Q _ (hg.comp hD).aemeasurable 0 _
      intro u
      have hset := source_conditional_constant_setIntegral P m hm _
        (hint (fun i => u*freq i)) _ (hCE (fun i => u*freq i)) A hA
      simp only [sourceBrownianDot_scale, sourceBrownianFrequencySquare_scale, smul_eq_mul] at hset
      have hc : (P A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top P A⟩
      have hv : 0 ≤ (v : ℝ)*sourceBrownianFrequencySquare freq :=
        mul_nonneg v.prop (sourceBrownianFrequencySquare_nonneg freq)
      change (∫ ω, Real.exp (u*sourceBrownianDot freq (D ω))
        ∂((P A)⁻¹ • P.restrict A)) = _
      rw [integral_smul_measure, hset]
      simp only [smul_eq_mul, ENNReal.toReal_inv, Measure.real_def, zero_mul, zero_add,
        Real.coe_toNNReal _ hv]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      congr 1
      ring
    rw [Measure.map_map hg hD]
    change Q.map (fun ω => sourceBrownianDot freq (D ω)) = _
    exact hl.map_eq.trans (sourceBrownianGaussian_dot_law freq v).map_eq.symm
  have h := congrArg (fun μ : Measure (Fin d → ℝ) => P A • μ) hQ
  change P A • (((P A)⁻¹ • P.restrict A).map D) = _ at h
  rw [Measure.map_smul _ hD.aemeasurable.restrict, smul_smul,
    ENNReal.mul_inv_cancel hp (measure_ne_top P A), one_smul] at h
  exact h

theorem source_conditional_laplace_law_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D) (v : ℝ≥0)
    (hint : ∀ freq : Fin d → ℝ, Integrable (fun ω => Real.exp (sourceBrownianDot freq (D ω))) P)
    (hCE : ∀ freq : Fin d → ℝ,
      P[(fun ω => Real.exp (sourceBrownianDot freq (D ω))) | m] =ᵐ[P]
        fun _ => Real.exp ((v : ℝ)*sourceBrownianFrequencySquare freq/2)) :
    letI : MeasurableSpace Ω := mΩ
    HasLaw D (sourceBrownianGaussian d v) P ∧
      Indep (MeasurableSpace.comap D inferInstance) m P := by
  letI : MeasurableSpace Ω := mΩ
  have hraw := source_conditional_laplace_restricted_law P m hm D hD v hint hCE
  have hl : P.map D=sourceBrownianGaussian d v := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using hraw Set.univ MeasurableSet.univ
  refine ⟨⟨hD.aemeasurable, hl⟩, ?_⟩
  apply (Indep_iff _ _ P).mpr
  intro U A hU hA
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  have h := congrArg (fun μ : Measure (Fin d → ℝ) => μ S) (hraw A hA)
  rw [Measure.map_apply hD hS, Measure.restrict_apply (hS.preimage hD), Measure.smul_apply] at h
  rw [← Measure.map_apply hD hS, hl]
  simpa only [smul_eq_mul, Set.inter_comm, mul_comm] using h

end ProSto.Brownian
