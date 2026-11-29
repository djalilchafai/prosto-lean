import ProSto.Brownian.KolmogorovDyadicHolder
import ProSto.Brownian.MBSLLNDyadicFloorApproximation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Source `kolcon`: measurable same-space continuous modification on [0,1],
constructed from floor chains and the original all-time moment condition.
This module is not the full global/all-exponent kolcon endpoint. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def kolconUnitTime (t : unitInterval) : ℝ≥0 := ⟨t, t.2.1⟩

theorem kolconFloorTime_tendsto (t : unitInterval) :
    Tendsto (fun n => kolconFloorTime n t) atTop (𝓝 (kolconUnitTime t)) := by
  apply NNReal.tendsto_coe.mp
  have hh := tendsto_dyadicFloorApproximation (t : ℝ) t.2.1
  change Tendsto (fun n => (Nat.floor ((t : ℝ)*2^n) : ℝ)/2^n) atTop (𝓝 (t : ℝ)) at hh
  change Tendsto (fun n => (kolconFloorTime n t : ℝ)) atTop (𝓝 (t : ℝ))
  simpa only [kolconFloorTime, kolconDyadicTime, kolconFloorIndex,
    NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using hh

/-- Moment convergence gives convergence in probability, by the printed Markov step. -/
theorem kolcon_time_sequence_in_measure
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure P (fun n => X (u n)) atTop (X t) := by
  apply tendstoInMeasure_of_ne_top
  intro a ha hatop
  have he : Tendsto (fun n => edist (u n) t) atTop (𝓝 0) := by
    simpa only [edist_self] using hu.edist (tendsto_const_nhds (x := t))
  have hb : Tendsto (fun n => c*(edist (u n) t)^(1+ε)) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hc (by linarith : 0 < 1+ε)).comp he
  have had : a^p ≠ 0 := by positivity
  have hdiv : Tendsto (fun n => c*(edist (u n) t)^(1+ε)/a^p) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hb (Or.inr had)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => zero_le)
  intro n
  have hset : {ω | a ≤ edist (X (u n) ω) (X t ω)} =
      {ω | a^p ≤ edist (X (u n) ω) (X t ω)^p} := by
    ext ω
    exact (ENNReal.rpow_le_rpow_iff hp).symm
  change P {ω | a ≤ edist (X (u n) ω) (X t ω)} ≤ c*(edist (u n) t)^(1+ε)/a^p
  rw [hset]
  exact (meas_ge_le_lintegral_div (hm _ _) had (by finiteness)).trans (by gcongr; exact hbound _ _)

/-- The same-space measurable continuous modification, on the unit interval.
Everywhere continuity is obtained by assigning zero outside a measurable
probability-one set. No continuous version or extension is a premise. -/
theorem kolcon_unit_holder_modification
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε γ : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hγ : 0 < γ) (hgap : γ*p < ε)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hX : ∀ t, Measurable (X t))
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∃ Y : unitInterval → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t, Y t =ᵐ[P] X (kolconUnitTime t)) ∧
      (∀ ω, ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun t => Y t ω)) := by
  classical
  let q : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  have hpow (n : ℕ) : q^n = (2 : ℝ≥0∞)^(-γ*n) := by
    dsimp [q]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hU := kolcon_actual_dyadic_uniform_bound P X p ε γ hp hgap c hc hm hbound
  obtain ⟨G, hGae, hGm, hG⟩ := hU.exists_measurable_mem
  have hE (ω : Ω) (hω : ω ∈ G) : ∃ C : ℝ≥0, ∀ n (i : Fin (2^n)),
      edist (X (kolconDyadicTime n (i.val+1)) ω) (X (kolconDyadicTime n i.val) ω) ≤ C*q^n := by
    obtain ⟨C, hC1, hC⟩ := hG ω hω
    exact ⟨C, fun n i => by simpa only [hpow] using hC n i⟩
  let Y : unitInterval → Ω → E := fun t ω => if ω ∈ G then kolconFloorLimit (fun s => X s ω) t else 0
  have hlim (t : unitInterval) (ω : Ω) :
      Tendsto (fun n => if ω ∈ G then X (kolconFloorTime n t) ω else 0) atTop (𝓝 (Y t ω)) := by
    by_cases hω : ω ∈ G
    · obtain ⟨C, hC⟩ := hE ω hω
      simpa only [Y, ite_eq_left hω] using kolconFloorLimit_tendsto (fun s => X s ω) C q
        ENNReal.coe_ne_top hq hC t
    · simp only [Y, ite_eq_right hω]
      exact tendsto_const_nhds
  have hYm (t : unitInterval) : Measurable (Y t) := by
    apply measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ G then X (kolconFloorTime n t) ω else 0)
      (fun n => (hX _).ite hGm measurable_const)
    exact tendsto_pi_nhds.mpr (hlim t)
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ G
    · obtain ⟨C, hC⟩ := hE ω hω
      simpa only [Y, ite_eq_left hω] using kolconFloorLimit_continuous (fun s => X s ω) C q
        ENNReal.coe_ne_top hq hC
    · simpa only [Y, ite_eq_right hω] using (continuous_const : Continuous (fun _ : unitInterval => (0 : E)))
  refine ⟨Y, hYm, hYc, ?_, ?_⟩
  · intro t
    have hmConv := kolcon_time_sequence_in_measure P X p ε hp hε c hc hm hbound
      (fun n => kolconFloorTime n t) (kolconUnitTime t) (kolconFloorTime_tendsto t)
    obtain ⟨ns, hns, hnsAE⟩ := hmConv.exists_seq_tendsto_ae
    filter_upwards [hGae, hnsAE] with ω hω hωsub
    have hωlim := (hlim t ω).comp hns.tendsto_atTop
    simp only [ite_eq_left hω] at hωlim
    exact tendsto_nhds_unique hωlim hωsub
  · intro ω
    by_cases hω : ω ∈ G
    · obtain ⟨C, hC1, hC⟩ := hG ω hω
      refine ⟨(kolconHolderConstant C γ).toNNReal, ?_⟩
      simpa only [Y, ite_eq_left hω] using
        kolconFloorLimit_holder (fun s => X s ω) C ENNReal.coe_ne_top γ hγ hC
    · refine ⟨0, ?_⟩
      simp only [Y, ite_eq_right hω]
      exact fun _ _ => by simp only [edist_self, ENNReal.coe_zero, zero_mul, le_refl]

end ProSto.Brownian
