import ProSto.Martingales.SourceMartingaleCltRandomAmplitude
import ProSto.Basics.SourceSlutskyCorollaries

/-! ch-martingales.tex lines 2797–2800: "Pourtant `M_n/√n → AZ` en loi, où
`Z ∼ N(0,1)` est indépendant de `A` : la limite est le mélange `½N(0,1)+½N(0,4)`".
If `A ∼ (δ_1+δ_2)/2` and `Z ∼ N(0,1)` are independent (on any probability space),
then the law of `AZ` is the mixture. Such a pair exists (product space), and
`M_n/√n` converges in law to `AZ`. -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

/-- If `A ∼ (δ_1+δ_2)/2` and `Z ∼ N(0,1)` are independent then `AZ` has law
`½N(0,1) + ½N(0,4)`. -/
theorem source_law_AZ_eq_mixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A Z : Ω → ℝ) (hA : Measurable A) (hZ : Measurable Z)
    (hind : IndepFun A Z P) (hlA : P.map A = sourceTwoPoint 1 2)
    (hlZ : P.map Z = gaussianReal 0 1) :
    P.map (fun ω => A ω * Z ω) = sourceGaussianMixture := by
  have hAZ : Measurable (fun ω => A ω * Z ω) := hA.mul hZ
  apply Measure.ext_of_charFun
  funext t
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hZ.aemeasurable).mp hind
  have hpair : Measurable (fun ω => (A ω, Z ω)) := hA.prodMk hZ
  have hg : Measurable (fun p : ℝ × ℝ => cexp (t * (p.1 * p.2) * I)) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ => cexp (t * (p.1 * p.2) * I))
      ((P.map A).prod (P.map Z)) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_exp_ofReal_mul_I])
  have e1 : (∫ p, cexp (t * (p.1 * p.2) * I) ∂(P.map (fun ω => (A ω, Z ω)))) =
      ∫ x, cexp (t * x * I) ∂(P.map (fun ω => A ω * Z ω)) := by
    rw [integral_map hpair.aemeasurable hg.aestronglyMeasurable,
      integral_map hAZ.aemeasurable (by fun_prop)]
    congr 1; funext ω; push_cast; ring
  rw [charFun_apply_real, ← e1, hjoint, integral_prod _ hint, hlA, sourceTwoPoint_integral,
    sourceGaussianMixture_charFun, hlZ]
  congr 1
  have hc (a : ℝ) : (∫ z, cexp (t * (a * z) * I) ∂gaussianReal 0 1) =
      cexp (-(((t * a)^2 / 2 : ℝ) : ℂ)) := by
    have := charFun_gaussianReal (μ := 0) (v := 1) (t * a)
    rw [charFun_apply_real] at this
    rw [show (fun z : ℝ => cexp (t * (a * z) * I)) = fun z : ℝ => cexp (((t * a : ℝ) : ℂ) * (z : ℂ) * I) by
      funext z; push_cast; ring_nf, this]
    congr 1; push_cast; ring
  rw [hc, hc]
  congr 2 <;> congr 1 <;> push_cast <;> ring

/-- Such a pair exists: on `ℝ × ℝ` with `((δ_1+δ_2)/2) ⊗ N(0,1)`, the coordinates. -/
theorem source_AZ_pair_exists :
    let ν : Measure (ℝ × ℝ) := (sourceTwoPoint 1 2).prod (gaussianReal 0 1)
    IsProbabilityMeasure ν ∧ IndepFun Prod.fst Prod.snd ν ∧
      ν.map Prod.fst = sourceTwoPoint 1 2 ∧ ν.map Prod.snd = gaussianReal 0 1 ∧
      ν.map (fun p => p.1 * p.2) = sourceGaussianMixture := by
  intro ν
  have h1 : ν.map Prod.fst = sourceTwoPoint 1 2 := by simp [ν]
  have h2 : ν.map Prod.snd = gaussianReal 0 1 := by simp [ν]
  have hind : IndepFun Prod.fst Prod.snd ν := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, h1, h2]
    simp [ν]
  exact ⟨inferInstance, hind, h1, h2,
    source_law_AZ_eq_mixture ν Prod.fst Prod.snd measurable_fst measurable_snd hind h1 h2⟩

/-- Lines 2797–2800: `M_n/√n → AZ` in law, for any independent `A ∼ (δ_1+δ_2)/2`,
`Z ∼ N(0,1)` (on any probability space carrying them), and the limit law is the
mixture `½N(0,1)+½N(0,4)`. -/
theorem source_random_amplitude_tendsto_AZ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (A Z : Ω → ℝ) (hA : Measurable A) (hZ : Measurable Z)
    (hind : IndepFun A Z Q) (hlA : Q.map A = sourceTwoPoint 1 2)
    (hlZ : Q.map Z = gaussianReal 0 1) :
    Q.map (fun ω => A ω * Z ω) = sourceGaussianMixture ∧
    TendstoInDistribution (fun n ω => sourceAmpM n ω / Real.sqrt n) atTop
      (fun ω => A ω * Z ω) (fun _ => sourceAmplitudeP) Q := by
  have hlaw := source_law_AZ_eq_mixture Q A Z hA hZ hind hlA hlZ
  refine ⟨hlaw, ?_⟩
  exact ProSto.Basics.tendstoInDistribution_of_limit_law sourceAmp_tendsto_mixture
    (hA.mul hZ).aemeasurable (by rw [Measure.map_id, hlaw])

/-- Concrete instance on the product space of `source_AZ_pair_exists`. -/
theorem source_random_amplitude_tendsto_AZ_example :
    TendstoInDistribution (fun n ω => sourceAmpM n ω / Real.sqrt n) atTop
      (fun p : ℝ × ℝ => p.1 * p.2) (fun _ => sourceAmplitudeP)
      ((sourceTwoPoint 1 2).prod (gaussianReal 0 1)) := by
  obtain ⟨_, hind, h1, h2, _⟩ := source_AZ_pair_exists
  exact (source_random_amplitude_tendsto_AZ _ Prod.fst Prod.snd measurable_fst measurable_snd
    hind h1 h2).2

end ProSto.Martingales
