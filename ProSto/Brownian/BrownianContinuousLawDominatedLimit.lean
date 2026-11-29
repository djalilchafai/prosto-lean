import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The bounded continuous test-function dominated-convergence step of
`strong:markov:bm`, ch-brownien.tex:1037–1064. Unlike the Poisson argument,
indicator tests are not continuous; finite-coordinate law equality is obtained
from bounded continuous functions. -/
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Brownian

theorem brownian_continuous_map_law_of_dominated_limit
    {Ω V : Type*} [MeasurableSpace Ω] [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure V)
    (f : Ω → V) (fn : ℕ → Ω → V) (hf : AEMeasurable f P)
    (hfn : ∀ n, AEMeasurable (fn n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => fn n ω) atTop (𝓝 (f ω)))
    (hlaw : ∀ n, P.map (fn n) = ν) : P.map f = ν := by
  have hν : IsFiniteMeasure ν := by
    rw [← hlaw 0]
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖g‖)
    (fun n => g.continuous.measurable.aestronglyMeasurable.comp_aemeasurable (hfn n))
    (integrable_const ‖g‖)
    (fun n => Filter.Eventually.of_forall fun ω => g.norm_coe_le_norm (fn n ω))
    (hlim.mono fun ω hω => g.continuous.continuousAt.tendsto.comp hω)
  have hcalc (h : Ω → V) (hm : AEMeasurable h P) :
      (∫ ω, g (h ω) ∂P) = ∫ v, g v ∂P.map h := by
    exact (integral_map hm g.continuous.aestronglyMeasurable).symm
  simp only [Function.comp_def] at hDCT
  simp_rw [hcalc _ (hfn _), hlaw] at hDCT
  rw [hcalc f hf] at hDCT
  exact tendsto_nhds_unique hDCT tendsto_const_nhds

end ProSto.Brownian
