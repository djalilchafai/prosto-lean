import ProSto.Basics.StableLevyCadlagProcessMeasurable

/-! Actual dense approximating increment vectors converge to the
constructed càdlàg process vectors. This is derived from its proved path
right continuity and actual coordinate measurability. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_dense_increment_convergence (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) :
    TendstoInDistribution
      (fun n (z : ℕ → ℝ) => toLp 2 (fun j : Fin k =>
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.succ) n)) z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (u (stableLevyDenseRightApprox u hu (v j.castSucc) n)) z))
      atTop (fun z : ℕ → ℝ => toLp 2 (fun j : Fin k =>
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.succ) z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.castSucc) z))
      (fun _ => (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let Y := stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
  let A := fun n (z : ℕ → ℝ) => toLp 2 (fun j : Fin k =>
    Y (u (stableLevyDenseRightApprox u hu (v j.succ) n)) z-
    Y (u (stableLevyDenseRightApprox u hu (v j.castSucc) n)) z)
  let Z := fun z : ℕ → ℝ => toLp 2 (fun j : Fin k => Y (v j.succ) z-Y (v j.castSucc) z)
  have hm (t : ℝ≥0) : Measurable (Y t) := stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu t
  have hAm (n : ℕ) : Measurable (A n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp
      (measurable_pi_iff.mpr (fun j => (hm _).sub (hm _)))
  have hZm : Measurable Z :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp
      (measurable_pi_iff.mpr (fun j => (hm _).sub (hm _)))
  have hAS : ∀ᵐ z ∂P, Tendsto (fun n => A n z) atTop (𝓝 (Z z)) := by
    apply Filter.Eventually.of_forall
    intro z
    have hcoord (t : ℝ≥0) : Tendsto (fun n => Y (u (stableLevyDenseRightApprox u hu t n)) z) atTop (𝓝 (Y t z)) := by
      have ht : Tendsto (fun n => u (stableLevyDenseRightApprox u hu t n)) atTop (𝓝[Ioi t] t) :=
        (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).comp
          (stableLevyDenseRightApprox_tendsto_filter u hu t)
      exact (stableLevyCadlagProcess_isCadlag α p hα hα2 hp0 hp1 u hu0 hu z).isRightContinuous t |>.tendsto.comp ht
    have hpi := tendsto_pi_nhds.mpr (fun j : Fin k => (hcoord (v j.succ)).sub (hcoord (v j.castSucc)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).continuousAt.tendsto.comp hpi
  exact (tendstoInMeasure_of_tendsto_ae (fun n => (hAm n).aestronglyMeasurable) hAS).tendstoInDistribution_of_aemeasurable
    (fun n => (hAm n).aemeasurable) hZm.aemeasurable

end ProSto.Basics
