import ProSto.Basics.SourceConvergenceConverses
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The three positive metrization claims in ch-rappels.tex lines 406–407. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def sourceProbabilityDistance (f g : Ω → ℝ) := ∫ ω, min 1 |f ω-g ω| ∂P

private theorem trunc_int (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω => min 1 |f ω-g ω|) P := by
  apply (integrable_const (μ:=P) (1:ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left ..

/-- A genuine metric on random variables modulo almost sure equality. -/
@[instance_reducible] def sourceProbabilityMetric : MetricSpace (Ω →ₘ[P] ℝ) where
  dist f g := sourceProbabilityDistance P f g
  dist_self f := by simp [sourceProbabilityDistance]
  dist_comm f g := by simp only [sourceProbabilityDistance,abs_sub_comm (f _) (g _)]
  dist_triangle f g h := by
    have m := integral_mono (trunc_int P f h f.measurable h.measurable)
      ((trunc_int P f g f.measurable g.measurable).add (trunc_int P g h g.measurable h.measurable))
      (fun ω => show min 1 |f ω-h ω| ≤ min 1 |f ω-g ω| + min 1 |g ω-h ω| by
        have hab := abs_sub_le (f ω) (g ω) (h ω)
        have hfg := abs_nonneg (f ω-g ω)
        have hgh := abs_nonneg (g ω-h ω)
        grind)
    simpa only [Pi.add_apply,sourceProbabilityDistance,integral_add (trunc_int P f g f.measurable g.measurable)
      (trunc_int P g h g.measurable h.measurable)] using m
  eq_of_dist_eq_zero := by
    intro f g h
    apply AEEqFun.ext
    have ez := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P (fun ω =>
      le_min zero_le_one (abs_nonneg (f ω-g ω)))) (trunc_int P f g f.measurable g.measurable)).mp h
    filter_upwards [ez] with ω hw
    change min 1 |f ω-g ω| = 0 at hw
    obtain e|e := eq_or_ne (f ω) (g ω)
    · exact e
    · exact (ne_of_gt (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr e))) hw).elim

/-- The expected truncated distance vanishes exactly for source probability
convergence. Its value on the actual observations is its value on AE classes. -/
theorem source_probability_metric_convergence (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hy : Measurable Y) :
    (∀ n, (sourceProbabilityMetric P).dist (AEEqFun.mk (X n) (hm n).aestronglyMeasurable)
        (AEEqFun.mk Y hy.aestronglyMeasurable) = sourceProbabilityDistance P (X n) Y) ∧
    (SourceProbabilityConverges P X Y ↔
      Tendsto (fun n => sourceProbabilityDistance P (X n) Y) atTop (𝓝 0)) := by
  refine ⟨?_,?_⟩
  · intro n
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_mk (X n) (hm n).aestronglyMeasurable,
      AEEqFun.coeFn_mk Y hy.aestronglyMeasurable] with ω hω gω
    rw [hω,gω]
  constructor
  · intro h
    have hpr : TendstoInMeasure P X atTop Y := tendstoInMeasure_iff_measureReal_dist.mpr h
    apply tendsto_of_subseq_tendsto
    intro ns hn
    obtain ⟨ms,_,hs⟩ := (hpr.comp hn).exists_seq_tendsto_ae
    refine ⟨ms,?_⟩
    have lim : ∀ᵐ ω ∂P, Tendsto (fun n => min 1 |X (ns (ms n)) ω-Y ω|) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hs] with ω hw
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).min (hw.sub_const (Y ω)).abs
    have bound (n : ℕ) : ∀ᵐ ω ∂P, ‖min 1 |X (ns (ms n)) ω-Y ω|‖ ≤ 1 := by
      filter_upwards [] with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left ..
    simpa only [sourceProbabilityDistance,integral_zero] using
      tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => (1:ℝ))
        (fun n => (trunc_int P _ _ (hm _) hy).aestronglyMeasurable) (integrable_const _) bound lim
  · intro h ε hε
    let r := min 1 ε
    have hr : 0<r := lt_min zero_lt_one hε
    have b (n : ℕ) : P.real {ω | ε≤|X n ω-Y ω|} ≤ sourceProbabilityDistance P (X n) Y/r := by
      apply (le_div_iff₀ hr).mpr
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=P) (s₂:={ω | r ≤ min 1 |X n ω-Y ω|})
        (fun ω hω => show min 1 ε ≤ min 1 |X n ω-Y ω| from min_le_min_left 1 (show ε ≤ |X n ω-Y ω| from hω)) (measure_ne_top _ _)) hr.le).trans ?_
      exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => le_min zero_le_one (abs_nonneg _))
        (trunc_int P _ _ (hm n) hy) r
    apply squeeze_zero (fun _ => measureReal_nonneg) b
    simpa using h.div_const r

omit [IsProbabilityMeasure P] in
/-- Source mean-order convergence is convergence in the norm metric on Lp. -/
theorem source_mean_metric_convergence (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (p : ℝ) (hp : 1≤p)
    (hm : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hy : MemLp Y (ENNReal.ofReal p) P) :
    SourceMeanOrderConverges P X Y p ↔
      Tendsto (fun n => dist ((hm n).toLp (X n)) (hy.toLp Y)) atTop (𝓝 0) := by
  have hp0 : 0<p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  rw [← tendsto_iff_dist_tendsto_zero,Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  simp only [SourceMeanOrderConverges,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by simpa using hp0 : ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top ((hm _).sub hy).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  rfl

/-- Weak convergence uses the metric on probability laws. Distinct observations
on the same space may represent the same point of this metric space. -/
theorem source_weak_metric_convergence (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hy : Measurable Y) :
    let law := fun (f : Ω → ℝ) (h : Measurable f) => (⟨P.map f,
      (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance⟩ : ProbabilityMeasure ℝ)
    let M := LevyProkhorov.probabilityMeasureHomeomorph (Ω:=ℝ)
    TendstoInDistribution X atTop Y (fun _ => P) P ↔
      Tendsto (fun n => dist (M (law (X n) (hm n))) (M (law Y hy))) atTop (𝓝 0) := by
  intro law M
  rw [← tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    exact M.continuous.continuousAt.tendsto.comp h.tendsto
  · intro h
    exact ⟨fun n => (hm n).aemeasurable,hy.aemeasurable,by
      change Tendsto (β:=ProbabilityMeasure ℝ) (fun n => law (X n) (hm n)) atTop (𝓝 (law Y hy))
      exact M.isInducing.tendsto_nhds_iff.mpr h⟩

end ProSto.Basics
