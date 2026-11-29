import Mathlib.Probability.Martingale.Upcrossing

/-! A derived almost-sure boundedness principle for monotone natural
counts with a uniform actual expectation bound. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_mono_nat_integral_bound_ae_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : ℕ → Ω → ℕ) (hm : ∀ n, Measurable (U n))
    (hmono : ∀ ω, Monotone (fun n => U n ω))
    (hint : ∀ n, Integrable (fun ω => (U n ω : ℝ)) P) (K : ℝ)
    (hK : ∀ n, (∫ ω, (U n ω : ℝ) ∂P) ≤ K) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, ∀ n, U n ω ≤ k := by
  have hmeas (n : ℕ) : Measurable (fun ω => (U n ω : ℝ≥0∞)) :=
    measurable_from_top.comp (hm n)
  have he (n : ℕ) : (∫⁻ ω, (U n ω : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (∫ ω, (U n ω : ℝ) ∂P) := by
    symm
    simpa only [ENNReal.ofReal_natCast] using
      ofReal_integral_eq_lintegral_ofReal (hint n)
        (Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg (U n ω)))
  have hle : (∫⁻ ω, ⨆ n, (U n ω : ℝ≥0∞) ∂P) ≤ ENNReal.ofReal K := by
    rw [lintegral_iSup' (fun n => (hmeas n).aemeasurable)
      (Filter.Eventually.of_forall (fun ω n m hnm => Nat.cast_le.mpr (hmono ω hnm)))]
    apply iSup_le
    intro n
    rw [he]
    exact ENNReal.ofReal_le_ofReal (hK n)
  have hae := ae_lt_top (Measurable.iSup hmeas)
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  filter_upwards [hae] with ω hω
  lift (⨆ n, (U n ω : ℝ≥0∞)) to ℝ≥0 using hω.ne with r hr
  obtain ⟨k,hk⟩ := exists_nat_ge r
  refine ⟨k,fun n => ?_⟩
  have hnr : (U n ω : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
    rw [hr]
    exact le_iSup (fun n => (U n ω : ℝ≥0∞)) n
  have hrk : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
  exact_mod_cast hnr.trans hrk

end ProSto.Basics
