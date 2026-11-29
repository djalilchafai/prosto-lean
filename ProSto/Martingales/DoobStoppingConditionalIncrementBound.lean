import ProSto.Martingales.DoobStoppedProcess
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# One conditional-increment estimate in Doob's integrable-time argument

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (ii)(c),
lines 674–677. For each `k`, the event `{T ≥ k+1}` is measurable at time `k`.
The course conditions `|M_{k+1}-M_k|` on `ℱ_k`, pulls out the indicator of
that event, and uses the conditional oscillation bound `C`. This module proves
that individual estimate with Mathlib's pull-out identity and integral
monotonicity. It is a component of the displayed series calculation; the
Tonelli summation over all `k` and the tail-sum identity giving `E(T)` are not
yet included here.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The expected absolute increment retained on `{T ≥ n+1}` is no larger than
the expectation of the indicator times its conditional expectation. Under
the source's bound, this is at most the corresponding indicator-times-`C`
integral. -/
theorem stopping_increment_integral_le_conditional_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (C : ℝ)
    (hOsc : ∀ n, ∀ᵐ ω ∂μ,
      μ[(fun ω => |M (n + 1) ω - M n ω|) | ℱ n] ω ≤ C)
    (n : ℕ) :
    (∫ ω, (Set.indicator {ω | n + 1 ≤ T ω} (fun _ => (1 : ℝ)) ω) *
      |M (n + 1) ω - M n ω| ∂μ) ≤
    C * μ.real {ω | n + 1 ≤ T ω} := by
  let A : Set Ω := {ω | n + 1 ≤ T ω}
  let I : Ω → ℝ := Set.indicator A (fun _ => (1 : ℝ))
  let d : Ω → ℝ := fun ω => |M (n + 1) ω - M n ω|
  let f : Ω → ℝ := fun ω => I ω * d ω
  have hA : MeasurableSet[ℱ n] A := by
    have hcompl : A = {ω | T ω ≤ n}ᶜ := by
      ext ω
      simp [A]
    rw [hcompl]
    exact (hT n).compl
  have hAmeas : MeasurableSet A := (ℱ.le n) A hA
  have hI_sm : StronglyMeasurable[ℱ n] I := by
    exact stronglyMeasurable_const.indicator hA
  have hd_int : Integrable d μ := by
    exact ((hM.integrable (n + 1)).sub (hM.integrable n)).abs
  have hf_int : Integrable f μ := by
    have h := hd_int.indicator hAmeas
    apply h.congr
    filter_upwards with ω
    simp [f, I, d, Set.indicator_apply]
  have hpull := condExp_mul_of_stronglyMeasurable_left hI_sm hf_int hd_int
  have hce_int : Integrable (μ[f | ℱ n]) μ := integrable_condExp
  have hprod_int : Integrable (fun ω => I ω * μ[d | ℱ n] ω) μ :=
    hce_int.congr hpull
  have hIC_int : Integrable (fun ω => I ω * C) μ := by
    have hconst : Integrable (fun _ : Ω => C) μ := integrable_const C
    have h := hconst.indicator hAmeas
    apply h.congr
    filter_upwards with ω
    simp [I, Set.indicator_apply]
  have hprod_le : (fun ω => I ω * μ[d | ℱ n] ω) ≤ᵐ[μ]
      fun ω => I ω * C := by
    filter_upwards [hOsc n] with ω hω
    by_cases hωA : ω ∈ A
    · simp [I, hωA]
      exact hω
    · simp [I, hωA]
  have hIntegralEq :
      (∫ ω, f ω ∂μ) = ∫ ω, I ω * μ[d | ℱ n] ω ∂μ := by
    calc
      (∫ ω, f ω ∂μ) = ∫ ω, μ[f | ℱ n] ω ∂μ :=
        (integral_condExp (ℱ.le n)).symm
      _ = ∫ ω, I ω * μ[d | ℱ n] ω ∂μ := integral_congr_ae hpull
  have hIC_eq : (∫ ω, I ω * C ∂μ) = C * μ.real A := by
    calc
      (∫ ω, I ω * C ∂μ) = ∫ ω, Set.indicator A (fun _ => C) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        by_cases hω : ω ∈ A <;> simp [I, hω]
      _ = ∫ ω in A, C ∂μ := integral_indicator hAmeas
      _ = C * μ.real A := by
        rw [setIntegral_const]
        simp [smul_eq_mul, mul_comm]
  calc
    (∫ ω, I ω * d ω ∂μ) = ∫ ω, f ω ∂μ := rfl
    _ = ∫ ω, I ω * μ[d | ℱ n] ω ∂μ := hIntegralEq
    _ ≤ C * μ.real A := (integral_mono_ae hprod_int hIC_int hprod_le).trans_eq hIC_eq

end ProSto.Martingales
