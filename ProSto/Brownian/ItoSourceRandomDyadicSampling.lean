import ProSto.Brownian.ItoSourceFiniteHorizonLeftSampling
import ProSto.Brownian.ItoSourceValueTruncation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Actual finite-horizon dyadic sampling of random càdlàg integrands.
Measurability is derived from the countably many original time sections.
The bounded-integrand product L2 limit below is not assumed as an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_random_dyadic_joint_measurable
    {Ω : Type*} [MeasurableSpace Ω] (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun p : ℝ × Ω => H (itoSourceDyadicSampleTime T n p.1) p.2) := by
  have hk : Measurable (fun p : ℝ × Ω =>
      Nat.floor ((2 : ℝ)^n * (itoSourceTimeChart T p.1 : ℝ))) :=
    Nat.measurable_floor.comp (measurable_const.mul
      (measurable_subtype_coe.comp ((itoSourceTimeChart_continuous T).measurable.comp measurable_fst)))
  have he : Measurable (fun p : ℕ × Ω => H (T * (p.1 : ℝ≥0)/(2 : ℝ≥0)^n) p.2) :=
    measurable_from_prod_countable_right (fun k => by
      change Measurable (H (T * (k : ℝ≥0)/(2 : ℝ≥0)^n))
      exact hH _)
  convert he.comp (hk.prodMk measurable_snd) using 1
  funext p
  congr 1
  apply NNReal.eq
  change (↑T : ℝ) * ((Nat.floor ((2 : ℝ)^n *
    (itoSourceTimeChart T p.1 : ℝ)) : ℝ)/(2 : ℝ)^n) =
      (↑T : ℝ) * (Nat.floor ((2 : ℝ)^n *
        (itoSourceTimeChart T p.1 : ℝ)) : ℝ)/(2 : ℝ)^n
  ring

lemma itoSource_random_dyadic_product_ae_of_joint_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : Measurable (fun p : ℝ≥0 × Ω => H p.1 p.2))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    ∀ᵐ p ∂itoSourceTimeProbability P T,
      Tendsto (fun n => H (itoSourceDyadicSampleTime T n p.1) p.2) atTop
        (𝓝 (H (Real.toNNReal p.1) p.2)) := by
  have hs (t : ℝ≥0) : Measurable (H t) := hH.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) :=
    hH.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hp : MeasurableSet {p : ℝ × Ω | Tendsto
      (fun n => H (itoSourceDyadicSampleTime T n p.1) p.2) atTop
        (𝓝 (H (Real.toNNReal p.1) p.2))} :=
    measurableSet_tendsto_fun (fun n => itoSource_random_dyadic_joint_measurable H hs T n) hm
  have hright : ∀ᵐ ω ∂P, ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => H (itoSourceDyadicSampleTime T n r) ω) atTop
        (𝓝 (H (Real.toNNReal r) ω)) := by
    filter_upwards [hc] with ω hω
    exact itoSource_cadlag_finite_horizon_dyadic_ae _ hω T
  exact (Measure.ae_prod_iff_ae_ae hp).mpr ((Measure.ae_ae_comm hp).mpr hright)

end
end ProSto.Brownian
