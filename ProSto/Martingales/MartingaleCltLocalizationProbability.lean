import ProSto.Martingales.MartingaleCltPredictableLocalization
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Active `tlcm-trunc` (a): probability of actual variance overflow and
preservation of limits on the no-overflow event. Bounded convergence in
probability is converted into the expected Lindeberg conclusion. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)

theorem martingaleClt_overflow_probability_tendsto (V : ℕ → Ω → ℝ)
    (hV : TendstoInMeasure P V atTop (fun _ => 1)) (C : ℝ) (hC : 1 < C) :
    Tendsto (fun n => P {ω | C < V n ω}) atTop (𝓝 0) := by
  have h := (tendstoInMeasure_iff_norm.mp hV) (C-1) (sub_pos.mpr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  change C < V n ω at hω
  change C-1 ≤ ‖V n ω-1‖
  rw [Real.norm_eq_abs]
  exact (by linarith : C-1 ≤ V n ω-1).trans (le_abs_self _)

/-- Actual agreement outside an event of vanishing probability suffices;
no coupling independence assumption is used. -/
theorem martingaleClt_change_probability_tendsto {E : Type*}
    (S T : ℕ → Ω → E) (V : ℕ → Ω → ℝ)
    (hV : TendstoInMeasure P V atTop (fun _ => 1)) (C : ℝ) (hC : 1 < C)
    (heq : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ C → S n ω = T n ω) :
    Tendsto (fun n => P {ω | S n ω ≠ T n ω}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (martingaleClt_overflow_probability_tendsto P V hV C hC) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [heq n] with ω hω hne
  exact lt_of_not_ge (fun hle => hne (hω hle))

theorem martingaleClt_localized_variance_tendsto (V W : ℕ → Ω → ℝ)
    (hV : TendstoInMeasure P V atTop (fun _ => 1)) (C : ℝ) (hC : 1 < C)
    (heq : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ C → W n ω = V n ω) :
    TendstoInMeasure P W atTop (fun _ => 1) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ho := martingaleClt_overflow_probability_tendsto P V hV C hC
  have hb := (tendstoInMeasure_iff_norm.mp hV) ε hε
  have hsum : Tendsto (fun n => P {ω | C < V n ω} + P {ω | ε ≤ ‖V n ω-1‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using ho.add hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
  intro n
  apply (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [heq n] with ω hω hbad
  by_cases hv : C < V n ω
  · exact Or.inl hv
  · right
    rwa [hω (le_of_not_gt hv)] at hbad

theorem martingaleClt_nonnegative_dominated_tendsto (V W : ℕ → Ω → ℝ)
    (hV : TendstoInMeasure P V atTop (0 : Ω → ℝ))
    (hW : ∀ n, ∀ᵐ ω ∂P, 0 ≤ W n ω ∧ W n ω ≤ V n ω) :
    TendstoInMeasure P W atTop (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_norm] at hV ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hV ε hε) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [hW n] with ω hω hbad
  simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] at hbad ⊢
  rw [abs_of_nonneg hω.1] at hbad
  exact (hbad.trans hω.2).trans (le_abs_self _)

/-- Bounded convergence in probability in the exact L1 form needed for the
localized Lindeberg quantity, derived from uniform integrability. -/
theorem martingaleClt_integral_tendsto_zero_of_bounded_in_probability [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (C : ℝ) (hbound : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ C)
    (hconv : TendstoInMeasure P f atTop (0 : Ω → ℝ)) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) := by
  have hconst : UnifIntegrable (fun _ : ℕ => fun _ : Ω => C) 1 P :=
    unifIntegrable_const le_rfl (by norm_num) (memLp_const C)
  have hui : UnifIntegrable f 1 P := by
    apply hconst.ae_mono hf
    intro n
    filter_upwards [hbound n] with ω hω
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self C))
  have hL := tendsto_Lp_finite_of_tendstoInMeasure (p := (1 : ℝ≥0∞)) le_rfl
    (by norm_num) hf (memLp_const (0 : ℝ)) hui hconv
  have hi (n : ℕ) : Integrable (f n) P :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (p := (1 : ℝ≥0∞)) (hf n) C (hbound n))
  simpa only [Pi.zero_apply,integral_zero] using tendsto_integral_of_L1' (0 : Ω → ℝ)
    (.of_forall hi) hL

end ProSto.Martingales
