import ProSto.Brownian.BrownianJointDensityMeasure
import ProSto.Brownian.RealPairUpperLowerMeasureExt
import ProSto.Brownian.BmreflecFullSourceTheorem

/-! Source bmdens(i): identify the actual (supremum, endpoint) law with the
printed joint density, using the preceding source reflection theorem and
explicit Gaussian-density integration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianSupremumEndpoint {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  (pathSupremum (B := B) t ω, B t ω)

lemma brownianSupremumEndpoint_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω)) (t : ℝ≥0) :
    Measurable (brownianSupremumEndpoint B t) :=
  (brownian_pathSupremum_measurable P B hm hc t).prodMk (hm t)

lemma brownianSupremumEndpoint_support {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    ∀ᵐ p ∂P.map (brownianSupremumEndpoint B t), 0 ≤ p.1 ∧ p.2 ≤ p.1 := by
  apply (ae_map_iff (brownianSupremumEndpoint_measurable P B hm hB.cont t).aemeasurable
    measurable_brownianJointDensitySupport).mpr
  filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
  have hcompact : IsCompact ((fun r => B r ω) '' Icc (0 : ℝ≥0) t) := isCompact_Icc.image hc
  have hzero : B 0 ω ≤ pathSupremum (B := B) t ω :=
    le_csSup hcompact.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  exact ⟨hz ▸ hzero, brownian_eval_le_pathSupremum B ω t hc⟩

/-- The full original joint density for positive time, with the ACTUAL raw
supremum and exactly the source's printed completion convention. -/
theorem bmdens_source_item_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) (ht : 0 < t) :
    P.map (brownianSupremumEndpoint B t) =
      volume.withDensity (fun p => ENNReal.ofReal (brownianSupremumEndpointDensityReal t p)) := by
  let : P.IsComplete := hcomplete.ambient_isComplete
  let μ := P.map (brownianSupremumEndpoint B t)
  let ν := brownianSupremumEndpointDensityMeasure t
  have hpair := brownianSupremumEndpoint_measurable P B hm hB.cont t
  let : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = P.map (brownianSupremumEndpoint B t) from rfl,
      Measure.map_apply hpair MeasurableSet.univ, preimage_univ, measure_univ]
  let : IsProbabilityMeasure ν := brownianJointDensityMeasure_isProbability t ht
  have heq : μ = ν := by
    apply realPair_measure_ext_triangular μ ν
      (brownianSupremumEndpoint_support P B hB hm t) (brownianJointDensityMeasure_support t)
    · intro D hD
      change (P.map (brownianSupremumEndpoint B t)) (univ ×ˢ D) = _
      rw [Measure.map_apply hpair (MeasurableSet.univ.prod hD),
        brownianJointDensityMeasure_marginal t ht D hD]
      have hset : (brownianSupremumEndpoint B t) ⁻¹' (univ ×ˢ D) = {ω | B t ω ∈ D} := by
        ext ω
        simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq,
          brownianSupremumEndpoint]
      rw [hset]
      exact (hB.toIsPreBrownianReal.hasLaw_eval t).measure_eq hD
    · intro a b ha hb
      change (P.map (brownianSupremumEndpoint B t)) (Ici a ×ˢ Iic b) = _
      rw [Measure.map_apply hpair (measurableSet_Ici.prod measurableSet_Iic),
        brownianJointDensityMeasure_reflection t ht a b ha hb]
      have hset : (brownianSupremumEndpoint B t) ⁻¹' (Ici a ×ˢ Iic b) =
          {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} := by rfl
      rw [hset, bmreflec_supremum_reflection P B hB hm a ha b hb t]
      exact (hB.toIsPreBrownianReal.hasLaw_eval t).measure_eq measurableSet_Ici
  calc
    P.map (brownianSupremumEndpoint B t) = ν := heq
    _ = volume.withDensity (fun p => ENNReal.ofReal (brownianSupremumEndpointDensityReal t p)) :=
      congrArg (fun f => volume.withDensity f) (brownianSupremumEndpointDensity_formula t ht)
end ProSto.Brownian
