import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The indicator dominated-convergence step in `strong:markov:pp`.
Finite coordinate vectors of counts have discrete topology, so every
bounded indicator test is continuous. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem poisson_discrete_map_law_of_dominated_limit
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [TopologicalSpace B] [DiscreteTopology B]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure B)
    (f : Ω → B) (fn : ℕ → Ω → B) (hf : Measurable f) (hfn : ∀ n, Measurable (fn n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => fn n ω) atTop (𝓝 (f ω)))
    (hlaw : ∀ n, P.map (fn n) = ν) : P.map f = ν := by
  classical
  ext D hD
  let g : B → ℝ≥0∞ := D.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hD
  have hbound : ∀ b, g b ≤ 1 := by
    intro b
    by_cases hb : b ∈ D <;> simp [g, hb]
  have hDCT := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ≥0∞))
    (fun n => hg.comp (hfn n))
    (fun n => Filter.Eventually.of_forall fun ω => hbound (fn n ω))
    (by simp [measure_ne_top P Set.univ])
    (hlim.mono fun ω hω =>
      (continuous_of_discreteTopology (f := g)).continuousAt.tendsto.comp hω)
  have hcalc (h : Ω → B) (hm : Measurable h) :
      (∫⁻ ω, g (h ω) ∂P) = (P.map h) D := by
    rw [← lintegral_map hg hm]
    change (∫⁻ b, D.indicator (fun _ => (1 : ℝ≥0∞)) b ∂P.map h) = _
    rw [lintegral_indicator hD, lintegral_one, Measure.restrict_apply_univ]
  simp only [Function.comp_def] at hDCT
  simp_rw [hcalc _ (hfn _), hlaw] at hDCT
  rw [hcalc f hf] at hDCT
  exact (tendsto_nhds_unique tendsto_const_nhds hDCT).symm

end ProSto.Poisson
