import Mathlib

/-! A nonnegative monotone integral limit with a derived finite expectation
bound. Used for actual truncated Brownian clocks in the iid LIL construction.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_nonnegative_monotone_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ) (F : Ω → ℝ)
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n, 0 ≤ᵐ[P] f n)
    (hF : 0 ≤ᵐ[P] F) (hm : ∀ᵐ ω ∂P, Monotone (fun n => f n ω))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)))
    (C : ℝ) (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ C) :
    Integrable F P ∧
      Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) := by
  have hmeas : AEStronglyMeasurable F P :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) hl
  have hconv := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (hm.mono fun ω hω => ENNReal.ofReal_mono.comp hω)
    (hl.mono fun ω hω => ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
  have hbound : (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto hconv
    exact Filter.Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
      exact ENNReal.ofReal_le_ofReal (hb n)
  have hFI : Integrable F P :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hF).mp
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  exact ⟨hFI, integral_tendsto_of_tendsto_of_monotone hi hFI hm hl⟩

end ProSto.Basics
