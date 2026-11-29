import ProSto.Basics.RappelsIntegralConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Limits of expectations in the original measure space, `ch-rappels.tex` lines 234–266. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The random supremum and its expectation are the actual sequence limits
for an almost surely increasing family of nonnegative extended random variables. -/
theorem source_monotone_expectation_limit (F : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (F n) μ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n => F n ω)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (⨆ n, F n ω))) ∧
      Tendsto (fun n => ∫⁻ ω, F n ω ∂μ) atTop (𝓝 (∫⁻ ω, ⨆ n, F n ω ∂μ)) ∧
      ((∫⁻ ω, ⨆ n, F n ω ∂μ) < ∞ ↔ (⨆ n, ∫⁻ ω, F n ω ∂μ) < ∞) := by
  have hI := rappels_monotone_convergence μ F hm hmono
  refine ⟨hmono.mono fun _ => tendsto_atTop_iSup,?_,by rw [hI]⟩
  rw [hI]
  exact tendsto_atTop_iSup fun _ _ hij => lintegral_mono_ae (hmono.mono fun _ h => h hij)

/-- Fatou's bound gives integrability of an a.s. limit when the nonnegative
variables have uniformly bounded expectations. -/
theorem source_fatou_integrable_nonnegative_limit (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] F n)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    {C : ℝ≥0∞} (hC : C < ∞) (hb : ∀ n, (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) ≤ C) :
    0 ≤ᵐ[μ] f ∧ Integrable f μ ∧
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) atTop := by
  have hpos : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_all_iff.mpr hn,hc] with ω hω ht
    exact ge_of_tendsto ht (Eventually.of_forall hω)
  have hlim : (fun ω => liminf (fun n => ENNReal.ofReal (F n ω)) atTop) =ᵐ[μ]
      fun ω => ENNReal.ofReal (f ω) := hc.mono fun ω ht => (ENNReal.continuous_ofReal.tendsto (f ω) |>.comp ht).liminf_eq
  have hfatou := rappels_fatou μ (fun n ω => ENNReal.ofReal (F n ω))
    (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hm n).aemeasurable)
  rw [lintegral_congr_ae hlim] at hfatou
  have hfin := hfatou.trans_lt <| lt_of_le_of_lt
    ((liminf_le_limsup (f := atTop)).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hb))) hC
  refine ⟨hpos,⟨aestronglyMeasurable_of_tendsto_ae _ hm hc,?_⟩,hfatou⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [lintegral_congr_ae (hpos.mono fun ω hω =>
    congrArg ENNReal.ofReal (Real.norm_of_nonneg hω))]
  exact hfin

/-- Domination yields both convergence of the first-mean distance and convergence
of the signed expectations. -/
theorem source_dominated_L1_and_expectation_limit (F : ℕ → Ω → ℝ) (f g : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ g ω)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) :
    (∀ n, Integrable (F n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => lpNorm (F n - f) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨hF,hf,hi⟩ := rappels_dominated_convergence μ F f g hm hg hb hc
  refine ⟨hF,hf,?_,hi⟩
  have hdist (n : ℕ) := lpNorm_one_eq_integral_norm ((hF n).sub hf).aestronglyMeasurable
  simp_rw [hdist]
  have hfbd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ g ω := by
    filter_upwards [hc, ae_all_iff.mpr hb] with ω ht hw
    exact le_of_tendsto ht.norm (Eventually.of_forall hw)
  have bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖‖F n ω - f ω‖‖ ≤ g ω + g ω := by
    filter_upwards [hb n,hfbd] with ω hw hfw
    simpa only [norm_norm] using (norm_sub_le _ _).trans (add_le_add hw hfw)
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => ‖F n ω - f ω‖) atTop (𝓝 ((fun _ : Ω => (0:ℝ)) ω)) :=
    hc.mono fun ω ht => by simpa using (ht.sub_const (f ω)).norm
  simpa using tendsto_integral_of_dominated_convergence (fun ω => g ω + g ω)
    (fun n => ((hm n).sub hf.aestronglyMeasurable).norm) (hg.add hg) bound lim

/-- The archived Scheffé criterion applies to signed integrable observations.
Under almost sure convergence the first-mean distance vanishes exactly when the
absolute first moments converge to the absolute first moment of the limit. -/
theorem source_archived_scheffe_signed (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n => lpNorm (F n - f) 1 μ) atTop (𝓝 0) ↔
      Tendsto (fun n => ∫ ω, |F n ω| ∂μ) atTop (𝓝 (∫ ω, |f ω| ∂μ)) := by
  let K := fun n ω => |F n ω| + |f ω| - |F n ω - f ω|
  have hK n : Integrable (K n) μ := ((hF n).abs.add hf.abs).sub ((hF n).sub hf).abs
  have hbd (n : ℕ) : ∀ᵐ ω ∂μ, ‖K n ω‖ ≤ |f ω| + |f ω| := by
    apply Eventually.of_forall
    intro ω
    have hupper := abs_sub (F n ω) (f ω)
    have hdiff := abs_sub_abs_le_abs_sub (F n ω) (f ω)
    simp only [K,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hupper)]
    linarith
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => K n ω) atTop (𝓝 (|f ω|+|f ω|)) := by
    filter_upwards [hc] with ω h
    simpa [K] using (h.abs.add_const |f ω|).sub (h.sub_const (f ω)).abs
  have h := tendsto_integral_of_dominated_convergence (fun ω => |f ω| + |f ω|)
    (fun n => (hK n).aestronglyMeasurable) (hf.abs.add hf.abs) hbd hlim
  let A := fun n => ∫ ω, |F n ω| ∂μ
  let B := fun n => lpNorm (F n - f) 1 μ
  let c := ∫ ω, |f ω| ∂μ
  have hid (n : ℕ) : ∫ ω, K n ω ∂μ = A n + c - B n := by
    dsimp only [K]
    rw [integral_sub (f := fun ω => |F n ω| + |f ω|) (g := fun ω => |F n ω - f ω|)
      ((hF n).abs.add hf.abs) ((hF n).sub hf).abs, integral_add (hF n).abs hf.abs]
    simp only [A,B,c,lpNorm_one_eq_integral_norm ((hF n).sub hf).aestronglyMeasurable,Real.norm_eq_abs,Pi.sub_apply]
  rw [integral_add hf.abs hf.abs] at h
  simp only [hid] at h
  change Tendsto (fun n => A n + c - B n) atTop (𝓝 (c+c)) at h
  change Tendsto B atTop (𝓝 0) ↔ Tendsto A atTop (𝓝 c)
  constructor
  · intro hb
    simpa only [sub_add_cancel, add_zero, add_sub_cancel_right] using (h.add hb).sub_const c
  · intro ha
    simpa only [sub_sub_cancel,sub_self] using (ha.add_const c).sub h

end ProSto.Basics
