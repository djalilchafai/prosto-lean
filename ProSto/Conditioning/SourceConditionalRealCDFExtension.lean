import ProSto.Conditioning.ConditionalKernelRectangleDisintegration
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Right-continuous extension of the course's repaired rational conditional
CDF, `ch-conditionnement.tex`, lines 1073–1079. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Conditioning

/-- The section on the real line is fixed by its rational cuts. This includes
the limits at both ends and right continuity at every real threshold. -/
theorem source_real_conditional_cdf_extension
    {F : Type*} [MeasurableSpace F] (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ]
    (z₀ : ℝ) (y : F) :
    let f := modifiedRationalHalfLineCDF ρ z₀ y
    let G := modifiedConditionalDistributionFunction ρ z₀ y
    (∀ t : ℝ, G t = ⨅ q : {q : ℚ // t < (q:ℝ)}, f q.1) ∧
    (∀ q : ℚ, G (q:ℝ) = f q) ∧ Monotone G ∧
    (∀ t, ContinuousWithinAt G (Ici t) t) ∧
    Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧
    (∀ t, G t ∈ Icc (0:ℝ) 1) ∧
    ∀ H : StieltjesFunction ℝ, (∀ q : ℚ, H (q:ℝ) = f q) → H = G := by
  intro f G
  have h := isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀
  refine ⟨modifiedConditionalDistributionFunction_eq_iInf ρ z₀ y,
    modifiedConditionalCDF_atRat ρ z₀ y,G.mono,G.right_continuous,
    h.tendsto_stieltjesFunction_atBot y,h.tendsto_stieltjesFunction_atTop y,
    fun t => ⟨h.stieltjesFunction_nonneg y t,h.stieltjesFunction_le_one y t⟩,?_⟩
  intro H hH
  ext t
  rw [← H.iInf_rat_gt_eq t, modifiedConditionalDistributionFunction_eq_iInf]
  simp_rw [hH]
  rfl

/-- The real CDF obtained by this extension evaluates every original
conditional half-line event, including thresholds outside the rationals. -/
theorem source_real_conditional_cdf_original_events
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (z₀ : ℝ) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    ∃ G : F → StieltjesFunction ℝ,
      (∀ y t, G y t = ⨅ q : {q : ℚ // t < (q : ℝ)}, modifiedRationalHalfLineCDF ρ z₀ y q.1) ∧
      (∀ y, Tendsto (G y) atBot (𝓝 0) ∧ Tendsto (G y) atTop (𝓝 1)) ∧
      (∀ t, Measurable (fun y => G y t)) ∧
      ∀ (t : ℝ) (B : Set F), MeasurableSet B →
        (P {ω | Y ω ∈ B ∧ Z ω ≤ t}).toReal = ∫ y in B, G y t ∂P.map Y := by
  intro ρ
  have hp := hY.prodMk hZ
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hm : jointFirstMarginal ρ = P.map Y := by
    change (P.map (fun ω => (Y ω, Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hp]
    rfl
  let G := modifiedConditionalDistributionFunction ρ z₀
  have hr := isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀
  have hG (t : ℝ) : Measurable (fun y => G y t) := hr.measurable_stieltjesFunction t
  refine ⟨G, modifiedConditionalDistributionFunction_eq_iInf ρ z₀,
    fun y => ⟨hr.tendsto_stieltjesFunction_atBot y,hr.tendsto_stieltjesFunction_atTop y⟩,
    hG,?_⟩
  intro t B hB
  let Q := conditionalProbabilityKernel ρ z₀
  let _ : IsMarkovKernel Q := conditionalProbabilityKernel_isMarkovKernel ρ z₀
  have hQg (y : F) : Q y (Iic t) = ENNReal.ofReal (G y t) :=
    conditionalStieltjesMeasure_Iic ρ z₀ y t
  have hrect : P {ω | Y ω ∈ B ∧ Z ω ≤ t} = ∫⁻ y in B, ENNReal.ofReal (G y t) ∂P.map Y := by
    calc
      _ = ρ (B ×ˢ Iic t) := (Measure.map_apply hp (hB.prod measurableSet_Iic)).symm
      _ = ((P.map Y) ⊗ₘ Q) (B ×ˢ Iic t) := by
        rw [← hm]
        exact jointMeasure_rectangle_eq_compProd ρ z₀ hB measurableSet_Iic
      _ = ∫⁻ y in B, Q y (Iic t) ∂P.map Y := Measure.compProd_apply_prod hB measurableSet_Iic
      _ = _ := setLIntegral_congr_fun hB (fun y _ => hQg y)
  rw [hrect]
  exact (integral_eq_lintegral_of_nonneg_ae (f := fun y => G y t)
    (Eventually.of_forall (fun y => hr.stieltjesFunction_nonneg y t))
    (hG t).aestronglyMeasurable).symm

end ProSto.Conditioning
