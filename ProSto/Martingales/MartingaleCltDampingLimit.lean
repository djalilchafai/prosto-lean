import ProSto.Martingales.MartingaleCltLocalizationProbability

/-! Active `tlcmart`: remove the variance compensator. Continuity at the
constant variance limit and its actual uniform bound yield the L1 error. -/
open MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)

theorem martingaleClt_in_probability_continuous_at_constant (V : ℕ → Ω → ℝ)
    (c : ℝ) (hV : TendstoInMeasure P V atTop (fun _ => c))
    (f : ℝ → ℝ) (hf : ContinuousAt f c) :
    TendstoInMeasure P (fun n ω => f (V n ω)) atTop (fun _ => f c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_iff_norm.mp hV) δ hδ) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ ‖f (V n ω)-f c‖ at hω
  change δ ≤ ‖V n ω-c‖
  by_contra hn
  have hclose : dist (V n ω) c < δ := by simpa only [dist_eq_norm] using lt_of_not_ge hn
  have hsmall := hd hclose
  rw [dist_eq_norm] at hsmall
  exact (not_lt_of_ge hω) hsmall

def martingaleCltDamping (t v : ℝ) : ℝ := Real.exp (-(t^2/2)*(1-v))

theorem martingaleCltDamping_bound (t v C : ℝ) (hv : v ≤ C) :
    ‖martingaleCltDamping t v-1‖ ≤ Real.exp ((t^2/2)*C)+1 := by
  have he : martingaleCltDamping t v ≤ Real.exp ((t^2/2)*C) := by
    apply Real.exp_le_exp.mpr
    have ha : 0 ≤ t^2/2 := by positivity
    nlinarith
  apply (norm_sub_le _ _).trans
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < martingaleCltDamping t v from Real.exp_pos _),norm_one]
  exact add_le_add he le_rfl

theorem martingaleCltDamping_L1_tendsto [IsProbabilityMeasure P]
    (V : ℕ → Ω → ℝ) (hVm : ∀ n, Measurable (V n))
    (hV : TendstoInMeasure P V atTop (fun _ => 1)) (C : ℝ)
    (hbound : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ C) (t : ℝ) :
    Tendsto (fun n => ∫ ω, ‖martingaleCltDamping t (V n ω)-1‖ ∂P) atTop (𝓝 0) := by
  have hf : ContinuousAt (fun v => ‖martingaleCltDamping t v-1‖) 1 := by
    unfold martingaleCltDamping
    fun_prop
  have hp := martingaleClt_in_probability_continuous_at_constant P V 1 hV _ hf
  simp only [martingaleCltDamping,sub_self,mul_zero,Real.exp_zero,norm_zero] at hp
  apply martingaleClt_integral_tendsto_zero_of_bounded_in_probability P _ _
    (Real.exp ((t^2/2)*C)+1) _ hp
  · intro n
    have hm : Measurable (fun ω => ‖martingaleCltDamping t (V n ω)-1‖) := by
      unfold martingaleCltDamping
      fun_prop
    exact hm.aestronglyMeasurable
  · intro n
    filter_upwards [hbound n] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact martingaleCltDamping_bound t (V n ω) C hω

end ProSto.Martingales
