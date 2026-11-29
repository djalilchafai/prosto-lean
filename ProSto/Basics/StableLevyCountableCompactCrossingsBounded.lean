import ProSto.Basics.StableLevyCountableGridUpcrossingIntegrals
import ProSto.Basics.StableLevyCountableCompactGrids
import ProSto.Basics.StableLevyMonotoneNatIntegralBound

/-! Actual almost-sure finite Fourier crossing counts on every compact
countable-time grid family, derived by monotone convergence and the
uniform upcrossing estimates. No path limit is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCountableGridUpcrossings_integrable (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (I : Finset ℕ) (L : ℂ →L[ℝ] ℝ)
    (a b : ℝ) (hab : a < b) :
    Integrable (fun z => (stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z : ℝ))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  have hm := stableLevyCountableGridUpcrossings_measurable α p θ u hu0 I L a b hab
  apply (integrable_const ((stableLevyObservationCount I u+1 : ℕ) : ℝ)).mono'
    ((measurable_from_top.comp hm).aestronglyMeasurable)
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  change (stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z : ℝ) ≤
    ((stableLevyObservationCount I u+1 : ℕ) : ℝ)
  apply Nat.cast_le.mpr
  exact upcrossingsBefore_le (N := stableLevyObservationCount I u+1)
    (fun n z => L (stableLevyCountableGridFourier α p θ u hu0 I z n)) z hab

theorem stableLevy_countable_fourier_compact_crossings_bounded (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (T : ℝ≥0)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, L z ≤ ‖z‖) (a b : ℝ) (hab : a < b) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∃ K : ℕ, ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
        (stableLevyCountableCompactGrid u T n) L a b z ≤ K := by
  let U := fun n => stableLevyCountableGridUpcrossings α p θ u hu0
    (stableLevyCountableCompactGrid u T n) L a b
  apply stableLevy_mono_nat_integral_bound_ae_bounded _ U
    (fun n => stableLevyCountableGridUpcrossings_measurable α p θ u hu0 _ L a b hab)
    (fun z n m hnm => stableLevyCountableGridUpcrossings_mono α p θ u hu0 _ _
      (stableLevyCountableCompactGrid_mono u T hnm) L a b hab z)
    (fun n => stableLevyCountableGridUpcrossings_integrable α p θ hα hα2 hp0 hp1 u hu0 _ L a b hab)
    ((Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a|)/(b-a))
  intro n
  have hb := stableLevy_countable_grid_upcrossing_integral_bound α p θ hα hα2 hp0 hp1 u hu0
    (stableLevyCountableCompactGrid u T n) T
    (stableLevyCountableCompactGrid_schedule_le u T n _) L hL a b hab
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  simpa only [U,mul_comm] using hb

end ProSto.Basics
