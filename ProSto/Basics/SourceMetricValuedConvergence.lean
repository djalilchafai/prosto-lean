import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Metric and normed random-variable extensions in ch-rappels.tex lines 400–402. -/
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Almost sure and probability convergence of metric-valued observations
are characterized by their actual scalar distance on the original space. -/
theorem source_metric_valued_convergence {E : Type*} [PseudoMetricSpace E]
    (X : ℕ → Ω → E) (Y : Ω → E) :
    ((∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => dist (X n ω) (Y ω)) atTop (𝓝 0)) ∧
    (TendstoInMeasure P X atTop Y ↔ ∀ ε>0, Tendsto
      (fun n => P.real {ω | ε ≤ dist (X n ω) (Y ω)}) atTop (𝓝 0)) := by
  exact ⟨⟨fun h => h.mono fun ω hw => tendsto_iff_dist_tendsto_zero.mp hw,
    fun h => h.mono fun ω hw => tendsto_iff_dist_tendsto_zero.mpr hw⟩,
    tendstoInMeasure_iff_measureReal_dist⟩

omit [IsProbabilityMeasure P] in
/-- In any normed additive group, Lp convergence of observations is
equivalent to their p-mean norm-difference tending to zero. -/
theorem source_normed_vector_mean_convergence {E : Type*} [NormedAddCommGroup E]
    (X : ℕ → Ω → E) (Y : Ω → E) (p : ℝ) (hp : 1≤p)
    (hm : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hy : MemLp Y (ENNReal.ofReal p) P) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    Tendsto (fun n => (hm n).toLp (X n)) atTop (𝓝 (hy.toLp Y)) ↔
      Tendsto (fun n => (∫⁻ ω, (‖X n ω - Y ω‖₊:ℝ≥0∞)^p ∂P)^(1/p)) atTop (𝓝 0) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0<p := by linarith
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0 : ENNReal.ofReal p≠0)
    ENNReal.ofReal_ne_top ((hm _).sub hy).aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  rfl

end ProSto.Basics
