import ProSto.Poisson.PoissonDyadicUpperMonotonicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor

/-! Source `strong:markov:bm`, 999–1076: actual stopped paths, including
infinite times, and the continuous-path limit of the printed strict upper
dyadic approximations. Only coordinate measurability and almost-sure path
continuity are used. No completeness of the filtration is imposed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
  [MeasurableSpace V] [BorelSpace V]

def sourceBrownianStoppedFuture (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞)
    (ω : Ω) (t : ℝ≥0) : V :=
  if T ω = ∞ then 0 else B ((T ω).toNNReal+t) ω

def sourceBrownianStoppedValue (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞) (ω : Ω) : V :=
  sourceBrownianStoppedFuture B T ω 0

def sourceBrownianStoppedShift (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞)
    (ω : Ω) (t : ℝ≥0) : V :=
  sourceBrownianStoppedFuture B T ω t - sourceBrownianStoppedValue B T ω

theorem sourceBrownianStoppedFuture_dyadic_measurable
    (B : ℝ≥0 → Ω → V) (hB : ∀ t, Measurable (B t))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (n : ℕ) :
    Measurable (sourceBrownianStoppedFuture B (poissonStoppingDyadic T n)) := by
  classical
  apply Measurable.of_eval
  intro t
  have hm : Measurable (fun ω => Nat.floor ((T ω).toNNReal * (2 : ℝ≥0)^n)) :=
    ((ENNReal.measurable_toNNReal.comp hT).mul_const _).nat_floor
  have heval : Measurable (fun p : ℕ × Ω => B (poissonDyadicTime n (p.1+1)+t) p.2) :=
    measurable_from_prod_countable_right fun k => by
      simpa only using hB (poissonDyadicTime n (k+1)+t)
  have he : (fun ω => sourceBrownianStoppedFuture B (poissonStoppingDyadic T n) ω t) =
      fun ω => if T ω = ∞ then 0 else
        B (poissonDyadicTime n (Nat.floor ((T ω).toNNReal * (2 : ℝ≥0)^n)+1)+t) ω := by
    funext ω
    by_cases hω : T ω = ∞
    · simp only [sourceBrownianStoppedFuture, poissonStoppingDyadic, ite_eq_left hω, ite_true]
    · simp only [sourceBrownianStoppedFuture, poissonStoppingDyadic, ite_eq_right hω,
        ENNReal.coe_ne_top, ite_false, ENNReal.toNNReal_coe]
      simp only [poissonDyadicUpper, poissonDyadicTime, Nat.cast_add, Nat.cast_one]
  have hbody := heval.comp (hm.prodMk measurable_id)
  dsimp only [Function.comp_def, id_eq] at hbody
  have hfinal : Measurable (fun ω => if T ω = ∞ then (0 : V) else
      B (poissonDyadicTime n (Nat.floor ((T ω).toNNReal * (2 : ℝ≥0)^n)+1)+t) ω) :=
    measurable_const.ite ((measurableSet_singleton ∞).preimage hT) hbody
  exact he.symm ▸ hfinal

theorem sourceBrownianStoppedFuture_dyadic_tendsto
    (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hω : Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Tendsto (fun n => sourceBrownianStoppedFuture B (poissonStoppingDyadic T n) ω t)
      atTop (𝓝 (sourceBrownianStoppedFuture B T ω t)) := by
  by_cases hf : T ω = ∞
  · simpa [sourceBrownianStoppedFuture, poissonStoppingDyadic, hf] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : V)) atTop (𝓝 0))
  · have hn (n : ℕ) : poissonStoppingDyadic T n ω ≠ ∞ :=
      ((poissonStoppingDyadic_finite_iff T n ω).mpr (lt_top_iff_ne_top.mpr hf)).ne
    have ht := (poissonStoppingDyadic_tendsto_finite T ω (lt_top_iff_ne_top.mpr hf)).add_const t
    simpa only [sourceBrownianStoppedFuture, ite_eq_right hf, ite_eq_right (hn _), Function.comp_def] using
      hω.continuousAt.tendsto.comp ht

/-- A single measurable path representative agrees at all times simultaneously.
This does not assert raw stopped-time measurability on an incomplete filtration. -/
theorem sourceBrownianStoppedFuture_aemeasurable
    (P : Measure Ω) (B : ℝ≥0 → Ω → V) (hB : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    AEMeasurable (sourceBrownianStoppedFuture B T) P := by
  classical
  obtain ⟨G, hGae, hGm, hGc⟩ := hc.exists_measurable_mem
  let f : Ω → ℝ≥0 → V := fun ω t => if ω ∈ G then sourceBrownianStoppedFuture B T ω t else 0
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro t
    apply measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ G then sourceBrownianStoppedFuture B (poissonStoppingDyadic T n) ω t else 0)
      (fun n => ((measurable_pi_apply t).comp
        (sourceBrownianStoppedFuture_dyadic_measurable B hB T hT n)).ite hGm measurable_const)
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hω : ω ∈ G
    · simpa only [f, ite_eq_left hω] using sourceBrownianStoppedFuture_dyadic_tendsto B T ω (hGc ω hω) t
    · simp only [f, ite_eq_right hω]
      exact tendsto_const_nhds
  apply hm.aemeasurable.congr
  filter_upwards [hGae] with ω hω
  funext t
  simp [f, hω]

theorem sourceBrownianStoppedValue_aemeasurable
    (P : Measure Ω) (B : ℝ≥0 → Ω → V) (hB : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    AEMeasurable (sourceBrownianStoppedValue B T) P :=
  (measurable_pi_apply 0).comp_aemeasurable
    (sourceBrownianStoppedFuture_aemeasurable P B hB hc T hT)

variable [SecondCountableTopology V]

theorem sourceBrownianStoppedShift_aemeasurable
    (P : Measure Ω) (B : ℝ≥0 → Ω → V) (hB : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    AEMeasurable (sourceBrownianStoppedShift B T) P := by
  let hf := sourceBrownianStoppedFuture_aemeasurable P B hB hc T hT
  let hg := sourceBrownianStoppedValue_aemeasurable P B hB hc T hT
  let f := hf.mk (sourceBrownianStoppedFuture B T)
  let g := hg.mk (sourceBrownianStoppedValue B T)
  have hm : Measurable (fun ω t => f ω t - g ω) :=
    Measurable.of_eval fun t => ((measurable_pi_apply t).comp hf.measurable_mk).sub hg.measurable_mk
  apply hm.aemeasurable.congr
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hω hω'
  funext t
  rw [sourceBrownianStoppedShift, hω, hω']

theorem sourceBrownianStoppedShift_dyadic_tendsto
    (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hω : Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Tendsto (fun n => sourceBrownianStoppedShift B (poissonStoppingDyadic T n) ω t)
      atTop (𝓝 (sourceBrownianStoppedShift B T ω t)) :=
  (sourceBrownianStoppedFuture_dyadic_tendsto B T ω hω t).sub
    (sourceBrownianStoppedFuture_dyadic_tendsto B T ω hω 0)

theorem sourceBrownianStoppedShift_continuous
    (B : ℝ≥0 → Ω → V) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hω : Continuous (fun t => B t ω)) :
    Continuous (sourceBrownianStoppedShift B T ω) := by
  change Continuous (fun t => (if T ω = ∞ then 0 else B ((T ω).toNNReal+t) ω) -
    (if T ω = ∞ then 0 else B ((T ω).toNNReal+0) ω))
  by_cases hf : T ω = ∞
  · simp only [hf, ite_true, sub_self]
    exact continuous_const
  · simp only [ite_eq_right hf]
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const

end ProSto.Brownian
