import ProSto.Brownian.BmpropSmallTimeSupAssembly
import ProSto.Brownian.EnglishBrownianInitialDefinitions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The right-hand limit in the proof of Blumenthal's law, French lines 615–621. -/

open MeasureTheory Filter
open scoped NNReal Topology

namespace ProSto.Brownian

/-- For a process continuous at the zero starting value almost surely, shifting
all observations by its value at a positive time tending to zero preserves the
limit of their bounded continuous test integral on any event. -/
theorem tendsto_shifted_multitime_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hz : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) (𝓝[>] 0) (𝓝 0))
    {k : ℕ} (times : Fin k → ℝ≥0) (A : Set Ω)
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ ω in A, f (fun i => X (times i) ω - X ε ω) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω in A, f (fun i => X (times i) ω) ∂P)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun ε =>
      (hf.measurable.comp (Measurable.of_eval fun i => (hm (times i)).sub (hm ε))).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => ae_of_all _ fun ω => hC _
  · exact integrable_const C
  · filter_upwards [ae_restrict_of_ae hz] with ω hω
    apply hf.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [sub_zero] using (tendsto_const_nhds (x := X (times i) ω)).sub hω

/-- For a germ event in the natural filtration of the original scalar French
Brownian motion, the expectation of the shifted test tends from the right to
the expectation of the unshifted test, at any strictly ordered positive times. -/
theorem IsFrenchSourceBrownian.tendsto_germ_indicator_multitime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (k : ℕ) (times : Fin (k + 1) ↪o {t : ℝ≥0 // 0 < t})
    (f : (Fin (k + 1) → ℝ) → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (A : Set Ω)
    (hA : MeasurableSet[bmpropF0plusAll (Filtration.natural (fun t ω => B t ω 0)
      (fun t => ((measurable_pi_apply 0).comp (hB.measurable t)).stronglyMeasurable))] A) :
    Tendsto (fun ε : ℝ≥0 =>
        ∫ ω, A.indicator (fun u => f (fun i => B (times i).val u 0 - B ε u 0)) ω ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, A.indicator (fun u => f (fun i => B (times i).val u 0)) ω ∂P)) := by
  let X := fun t ω => B t ω 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
  have hAambient : MeasurableSet A := by
    apply bmpropF0plus_le_ambient F A
    rw [bmpropF0plus_eq_all]
    exact hA
  have hz : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hB.continuous_ae, h0] with ω hc hω
    have h := (((continuous_apply (0 : Fin 1)).comp hc).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    change Tendsto (fun t => B t ω 0) (𝓝[>] 0) (𝓝 (B 0 ω 0)) at h
    rw [hω] at h
    exact h
  simp only [integral_indicator hAambient]
  exact tendsto_shifted_multitime_setIntegral hm hz (fun i => (times i).val) A f hf C hC

end ProSto.Brownian
