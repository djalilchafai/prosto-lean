import ProSto.Brownian.KolmogorovUnitModification
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! An explicit sufficient summability hypothesis for the metric-index chaining
adaptation mentioned in the footnote at French lines 1490–1492. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Brownian

/-- The moment estimate yields stochastic continuity for an arbitrary metric index. -/
theorem kolmogorov_metric_moment_stochastic_continuity
    {Ω T E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (X : T → Ω → E) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^q)
    (u : ℕ → T) (t : T) (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure P (fun n => X (u n)) atTop (X t) := by
  apply tendstoInMeasure_of_ne_top
  intro a ha hatop
  have he : Tendsto (fun n => edist (u n) t) atTop (𝓝 0) := by
    simpa only [edist_self] using hu.edist (tendsto_const_nhds (x := t))
  have hb : Tendsto (fun n => c*(edist (u n) t)^q) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hc hq).comp he
  have had : a^p ≠ 0 := by positivity
  have hdiv : Tendsto (fun n => c*(edist (u n) t)^q/a^p) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hb (Or.inr had)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => zero_le)
  intro n
  have hset : {ω | a ≤ edist (X (u n) ω) (X t ω)} =
      {ω | a^p ≤ edist (X (u n) ω) (X t ω)^p} := by
    ext ω
    exact (ENNReal.rpow_le_rpow_iff hp).symm
  change P {ω | a ≤ edist (X (u n) ω) (X t ω)} ≤ c*(edist (u n) t)^q/a^p
  rw [hset]
  exact (meas_ge_le_lintegral_div (hm _ _) had (by finiteness)).trans (by gcongr; exact hbound _ _)

/-- Summable probabilities of dense-set oscillations suffice for a continuous
same-space modification on a metric index, with a complete metric target.
The scales governing the index and the values may be chosen separately. -/
theorem kolmogorov_metric_chaining_modification
    {Ω T E : Type*} [MeasurableSpace Ω] [MetricSpace T] [MetricSpace E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (e₀ : E)
    (P : Measure Ω) (X : T → Ω → E) (hX : ∀ t, Measurable (X t))
    {D : Set T} (hD : Dense D) (δ r : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto r atTop (𝓝 0))
    (hsum : (∑' n, P {ω | ∃ s t : D, dist (s : T) t < δ n ∧
        r n ≤ dist (X s ω) (X t ω)}) ≠ ∞)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^q) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ ω, UniformContinuous (fun t => Y t ω)) ∧ (∀ t, Y t =ᵐ[P] X t) := by
  classical
  have hu : ∀ᵐ ω ∂P, UniformContinuous (fun s : D => X s ω) := by
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨n, hn, hrn⟩ := (hω.and (hr.eventually (Iio_mem_nhds hε))).exists
    refine ⟨δ n, hδ n, fun s t hst => ?_⟩
    exact lt_of_lt_of_le (lt_of_not_ge (fun h => hn ⟨s,t,hst,h⟩)) hrn.le
  obtain ⟨G,hGae,hGm,hG⟩ := hu.exists_measurable_mem
  let Y (t : T) (ω : Ω) := if ω ∈ G then hD.extend (fun s : D => X s ω) t else e₀
  have hcY (ω : Ω) : UniformContinuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [Y, ite_eq_left hω] using hD.uniformContinuous_extend (hG ω hω)
    · simpa only [Y, ite_eq_right hω] using (uniformContinuous_const : UniformContinuous (fun _ : T => e₀))
  have hsections (t : T) : Measurable (Y t) ∧ Y t =ᵐ[P] X t := by
    obtain ⟨u,huD,hut⟩ := mem_closure_iff_seq_limit.mp (hD t)
    let Z (n : ℕ) (ω : Ω) := if ω ∈ G then X (u n) ω else e₀
    have hlim (ω : Ω) : Tendsto (fun n => Z n ω) atTop (𝓝 (Y t ω)) := by
      have eq (n) : Y (u n) ω = Z n ω := by
        by_cases hω : ω ∈ G
        · simpa only [Y,Z,ite_eq_left hω] using hD.extend_of_ind (hG ω hω) (⟨u n,huD n⟩ : D)
        · simp [Y,Z,hω]
      simpa only [Function.comp_def,eq] using ((hcY ω).continuous.tendsto t).comp hut
    refine ⟨measurable_of_tendsto_metrizable (f := Z)
      (fun n => (hX _).ite hGm measurable_const) (tendsto_pi_nhds.mpr hlim), ?_⟩
    have hconv := kolmogorov_metric_moment_stochastic_continuity P X p q hp hq c hc hm hbound u t hut
    obtain ⟨ns,hns,hae⟩ := hconv.exists_seq_tendsto_ae
    filter_upwards [hGae,hae] with ω hω hlim'
    have hsub := (hlim ω).comp hns.tendsto_atTop
    simp only [Z, ite_eq_left hω,Function.comp_def] at hsub
    exact tendsto_nhds_unique hsub hlim'
  exact ⟨Y, fun t => (hsections t).1, hcY,fun t => (hsections t).2⟩

end ProSto.Brownian
