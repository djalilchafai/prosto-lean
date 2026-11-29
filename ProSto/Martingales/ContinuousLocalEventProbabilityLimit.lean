import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Measurable events which eventually fail on almost every actual path
have probabilities tending to zero. This generic lemma derives the limit by
dominated convergence and does not supply any source oscillation contract. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_event_probability_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Set Ω)
    (hE : ∀ n, MeasurableSet (E n))
    (hevent : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n) :
    Tendsto (fun n => P (E n)) atTop (𝓝 0) := by
  let f (n : ℕ) : Ω → ℝ := (E n).indicator (fun _ => 1)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    filter_upwards [hevent] with ω hω
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hω] with n hn
    exact Set.indicator_of_notMem hn _
  have hd := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (stronglyMeasurable_const.indicator (hE n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n => Eventually.of_forall (fun ω => by
      change ‖(E n).indicator (fun _ : Ω => (1 : ℝ)) ω‖ ≤ 1
      by_cases hω : ω ∈ E n <;> simp [hω])) hlim
  have hi (n : ℕ) : (∫ ω, f n ω ∂P)=(P (E n)).toReal := by
    rw [integral_indicator (hE n)]
    simp
    rfl
  have hreal : Tendsto (fun n => (P (E n)).toReal) atTop (𝓝 0) := by
    simp only [integral_zero] at hd
    change Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) at hd
    simpa only [hi] using hd
  exact (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top P (E n))).1 hreal

end
end ProSto.Martingales
