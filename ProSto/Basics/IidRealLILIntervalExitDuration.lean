import ProSto.Basics.IidRealLILIntervalExitClock
import ProSto.Basics.IidRealLILMonotoneIntegral

/-! Expected duration of the actual two-sided Brownian exit. Monotone
convergence establishes integrability of the clock from the bounded stopped
square identity; dominated convergence identifies its mean as `a*b`.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILIntervalExit_duration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    Integrable (fun ω => ((iidRealLILIntervalExit B a b ω).toNNReal : ℝ)) P ∧
      (∫ ω, ((iidRealLILIntervalExit B a b ω).toNNReal : ℝ) ∂P) = (a : ℝ) * b := by
  let T := iidRealLILIntervalExit B a b
  let Tn := iidRealLILIntervalExitCutoff B a b
  have hh (n : ℕ) := iidRealLILIntervalExitCutoff_clock_identity hB hm a b n
  have hf (n : ℕ) (ω : Ω) : Tn n ω ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hevent : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Tn n ω = T ω := by
    filter_upwards [iidRealLILIntervalExit_finite_endpoints hB hm a b] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge ((T ω).toNNReal : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : T ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      have hfT : T ω ≠ ∞ := hω.1.ne
      rw [← ENNReal.coe_toNNReal hfT, ENNReal.coe_le_coe]
      exact_mod_cast hN.trans (show (N : ℝ) ≤ n from by exact_mod_cast hn)
    exact min_eq_left hle
  have hbound (n : ℕ) : ∀ᵐ ω ∂P,
      ‖(B (Tn n ω).toNNReal ω)^2‖ ≤ ((a : ℝ) + b)^2 := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
    have ht : (((Tn n ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T ω := by
      rw [ENNReal.coe_toNNReal (hf n ω)]
      exact min_le_left _ _
    have hb := iidRealLILIntervalExit_bounds B a b ω hc hz _ ht
    have ha : |B (Tn n ω).toNNReal ω| ≤ (a : ℝ) + b := by
      rw [abs_le]
      constructor <;> linarith [a.property, b.property]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (B (Tn n ω).toNNReal ω)]
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => ((Tn n ω).toNNReal : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro ω n k hnk
    exact_mod_cast ENNReal.toNNReal_mono (hf k ω)
      (min_le_min_left _ (show ((n : ℝ≥0) : ℝ≥0∞) ≤ k from by exact_mod_cast hnk))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ((Tn n ω).toNNReal : ℝ)) atTop
      (𝓝 ((T ω).toNNReal : ℝ)) := by
    filter_upwards [hevent] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn => by
      change ((T ω).toNNReal : ℝ) = ((Tn n ω).toNNReal : ℝ)
      rw [hn])
  have hbint (n : ℕ) : (∫ ω, ((Tn n ω).toNNReal : ℝ) ∂P) ≤ ((a : ℝ) + b)^2 := by
    rw [(hh n).2.2]
    have hb : (fun ω => (B (Tn n ω).toNNReal ω)^2) ≤ᵐ[P]
        fun _ => ((a : ℝ) + b)^2 := by
      filter_upwards [hbound n] with ω hω
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hω)
    simpa using integral_mono_ae (hh n).2.1 (integrable_const (((a : ℝ) + b)^2)) hb
  have hclock := iidRealLIL_nonnegative_monotone_integral P
    (fun n ω => ((Tn n ω).toNNReal : ℝ)) (fun ω => ((T ω).toNNReal : ℝ))
    (fun n => (hh n).1) (fun _ => Filter.Eventually.of_forall fun _ => NNReal.coe_nonneg _)
    (Filter.Eventually.of_forall fun _ => NNReal.coe_nonneg _) hmono hlim _ hbint
  have hsquarelim : ∀ᵐ ω ∂P, Tendsto (fun n => (B (Tn n ω).toNNReal ω)^2) atTop
      (𝓝 ((B (T ω).toNNReal ω)^2)) := by
    filter_upwards [hevent] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn => by
      change (B (T ω).toNNReal ω)^2 = (B (Tn n ω).toNNReal ω)^2
      rw [hn])
  have hsquare := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => ((a : ℝ) + b)^2) (fun n => (hh n).2.1.aestronglyMeasurable)
    (integrable_const _) hbound hsquarelim
  have hsquare' : Tendsto (fun n => ∫ ω, ((Tn n ω).toNNReal : ℝ) ∂P) atTop
      (𝓝 ((a : ℝ) * b)) := by
    have hv : (∫ ω, (B (T ω).toNNReal ω)^2 ∂P) = (a : ℝ) * b :=
      iidRealLILIntervalExit_terminal_second_moment hB hm a b
    rw [hv] at hsquare
    exact hsquare.congr (fun n => (hh n).2.2.symm)
  exact ⟨hclock.1, tendsto_nhds_unique hclock.2 hsquare'⟩

end ProSto.Basics
