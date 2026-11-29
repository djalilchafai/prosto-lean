import ProSto.Basics.StableLevyCadlagProcessMeasurable
import ProSto.Basics.StableLevyCountableFullStochasticContinuity

/-! The constructed measurable càdlàg process agrees almost surely with
every actual countable-model coordinate, by the derived stochastic
continuity and uniqueness of limits in probability. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_countable_ae_eq (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (i : ℕ) :
    stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u i) =ᵐ[
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))] (fun z => z i) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let q := stableLevyDenseRightApprox u hu (u i)
  have hAS : ∀ᵐ z ∂P, Tendsto (fun n => z (q n)) atTop
      (𝓝 (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u i) z)) := by
    filter_upwards [(stableLevyCountableRegularGoodSet_spec α p hα hα2 hp0 hp1 u hu0).2.1] with z hz
    exact (stableLevyCadlagProcess_dense_right_limit α p hα hα2 hp0 hp1 u hu0 (u i) z hz).comp
      (stableLevyDenseRightApprox_tendsto_filter u hu (u i))
  have hY := tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_pi_apply (q n)).aestronglyMeasurable) hAS
  have hX := stableLevyCountableProcessLaw_stochastic_continuity α p hα hα2 hp0 hp1 u i q
    (stableLevyDenseRightApprox_time_tendsto u hu (u i))
  exact tendstoInMeasure_ae_unique hY hX

theorem stableLevyCadlagProcess_countable_simultaneous_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ i, stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u i) z = z i :=
  ae_all_iff.mpr (fun i => stableLevyCadlagProcess_countable_ae_eq α p hα hα2 hp0 hp1 u hu0 hu i)

end ProSto.Basics
