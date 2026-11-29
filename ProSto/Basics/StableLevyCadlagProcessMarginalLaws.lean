import ProSto.Basics.StableLevyCadlagProcessCountableVersion
import ProSto.Basics.StableLevyProcessMarginalContinuity

/-! Actual marginal laws at every real time of the constructed measurable
càdlàg process. They are recovered from dense coordinates, path right
continuity and the proved stable semigroup, not postulated as a contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_hasLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (t : ℝ≥0) :
    HasLaw (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t)
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let Y := stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
  let q := stableLevyDenseRightApprox u hu t
  have hYm (s : ℝ≥0) : Measurable (Y s) := stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu s
  have htime : Tendsto (fun n => u (q n)) atTop (𝓝 t) := stableLevyDenseRightApprox_time_tendsto u hu t
  have hwithin : Tendsto (fun n => u (q n)) atTop (𝓝[Ioi t] t) :=
    (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).comp
      (stableLevyDenseRightApprox_tendsto_filter u hu t)
  have hAS : ∀ᵐ z ∂P, Tendsto (fun n => Y (u (q n)) z) atTop (𝓝 (Y t z)) := by
    apply Filter.Eventually.of_forall
    intro z
    exact (stableLevyCadlagProcess_isCadlag α p hα hα2 hp0 hp1 u hu0 hu z).isRightContinuous t |>.tendsto.comp hwithin
  have hM := tendstoInMeasure_of_tendsto_ae (fun n => (hYm (u (q n))).aestronglyMeasurable) hAS
  have hconv := hM.tendstoInDistribution_of_aemeasurable
    (fun n => (hYm (u (q n))).aemeasurable) (hYm t).aemeasurable
  have hl (n : ℕ) : HasLaw (Y (u (q n))) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u (q n))) P :=
    (stableLevyCountableProcessLaw_eval α p hα hα2 hp0 hp1 u (q n)).congr
      (stableLevyCadlagProcess_countable_ae_eq α p hα hα2 hp0 hp1 u hu0 hu (q n))
  refine ⟨(hYm t).aemeasurable,Measure.ext_of_charFun ?_⟩
  funext θ
  have hchar := hconv.tendsto_charFun θ
  simp_rw [(hl _).map_eq] at hchar
  have htarget : Tendsto (fun n => charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u (q n))) θ)
      atTop (𝓝 (charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t) θ)) := by
    simp_rw [stableLevyProcessMarginal_characteristic]
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp htime)
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hc.mul_const _)
  exact tendsto_nhds_unique hchar htarget

end ProSto.Basics
