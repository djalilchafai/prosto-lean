import ProSto.Poisson.PoissonDyadicUpperApproximation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.Cadlag

/-! Joint measurability is derived from original measurable time sections
and right continuity. AE càdlàg paths yield actual time×probability AE
measurability without completing the original sigma algebra. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
open ProSto.Poisson
noncomputable section

lemma itoSource_right_sample_tendsto (f : ℝ≥0 → ℝ) (hf : IsRightContinuous f) (t : ℝ≥0) :
    Tendsto (fun n => f (poissonDyadicUpper n t)) atTop (𝓝 (f t)) := by
  have ht : Tendsto (fun n => poissonDyadicUpper n t) atTop (𝓝[Ioi t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨poissonDyadicUpper_tendsto t,
      Filter.Eventually.of_forall (fun n => poissonDyadicUpper_gt n t)⟩
  exact Filter.Tendsto.comp (hf t) ht

lemma itoSource_countable_sample_joint_measurable
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (u : A → ℝ≥0) (hu : Measurable u) (n : ℕ) :
    Measurable (fun p : A × Ω => H (poissonDyadicUpper n (u p.1)) p.2) := by
  have hk : Measurable (fun p : A × Ω => Nat.floor (u p.1 * (2 : ℝ≥0)^n)) :=
    by fun_prop
  have he : Measurable (fun p : ℕ × Ω => H (((p.1+1 : ℕ) : ℝ≥0)/2^n) p.2) :=
    measurable_from_prod_countable_right (fun k => by
      change Measurable (H (((k+1 : ℕ) : ℝ≥0)/2^n))
      exact hH _)
  have heq : (fun p : A × Ω => H (poissonDyadicUpper n (u p.1)) p.2) =
      (fun q : ℕ × Ω => H (((q.1+1 : ℕ) : ℝ≥0)/2^n) q.2) ∘
        (fun p : A × Ω => (Nat.floor (u p.1 * (2 : ℝ≥0)^n), p.2)) := by
    funext p
    simp only [Function.comp_apply, poissonDyadicUpper]
  rw [heq]
  exact he.comp (hk.prodMk measurable_snd)

/-- Everywhere right-continuous paths and original measurable sections
suffice for ordinary joint measurability, even after an arbitrary measurable
time substitution. -/
theorem itoSource_rightContinuous_joint_measurable
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ ω, IsRightContinuous (fun t => H t ω))
    (u : A → ℝ≥0) (hu : Measurable u) :
    Measurable (fun p : A × Ω => H (u p.1) p.2) := by
  apply measurable_of_tendsto_metrizable
    (fun n => itoSource_countable_sample_joint_measurable H hH u hu n)
  exact tendsto_pi_nhds.mpr (fun p => itoSource_right_sample_tendsto _ (hc p.2) (u p.1))

/-- The AE path convention gives joint AE measurability on the actual
product measure. No raw joint-measurability or completed-space contract
is assumed. -/
theorem itoSource_cadlag_joint_aemeasurable
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (u : A → ℝ≥0) (hu : Measurable u) :
    AEMeasurable (fun p : A × Ω => H (u p.1) p.2) (μ.prod P) := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n (p : A × Ω) => H (poissonDyadicUpper n (u p.1)) p.2)
    (fun n => (itoSource_countable_sample_joint_measurable H hH u hu n).aemeasurable)
  have hprod := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hc
  filter_upwards [hprod] with p hp
  exact itoSource_right_sample_tendsto _ hp.isRightContinuous (u p.1)

/-- The source's adapted AE-càdlàg hypotheses derive the exact real-time
product measurability needed for expected-energy integration. -/
theorem itoSource_adapted_cadlag_realTime_aemeasurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    AEMeasurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)
      ((volume : Measure ℝ).prod P) :=
  itoSource_cadlag_joint_aemeasurable (volume : Measure ℝ) P H
    (fun t => (hH t).mono (F.le t) le_rfl) hc Real.toNNReal measurable_real_toNNReal

end
end ProSto.Brownian
