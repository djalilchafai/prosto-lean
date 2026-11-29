import ProSto.Basics.StableLevyLocalJ1ValueScaling
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded nonnegative integrands with a finite pointwise comparison
factor have the same zero-integral convergence implication. The proof
uses actual L1 convergence, almost-everywhere subsequences and dominated
convergence; no uniform bound on the comparison factor is imposed. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_bounded_integral_comparison {A : Type*} [MeasurableSpace A]
    (Q : Measure A) [IsFiniteMeasure Q] (f g : ℕ → A → ℝ) (C : A → ℝ)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    (hf0 : ∀ n t,0 ≤ f n t) (hf1 : ∀ n t,f n t ≤ 1)
    (hg0 : ∀ n t,0 ≤ g n t) (hg1 : ∀ n t,g n t ≤ 1)
    (hcompare : ∀ᵐ t ∂Q,∀ n,g n t ≤ C t*f n t)
    (hlim : Tendsto (fun n => ∫ t,f n t ∂Q) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t,g n t ∂Q) atTop (𝓝 0) := by
  have hfi (n : ℕ) : Integrable (f n) Q :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hf n).aestronglyMeasurable
      (Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hf0 n t)];exact hf1 n t))
  have hLp : Tendsto (fun n => eLpNorm (f n) 1 Q) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (f n) 1 Q = ENNReal.ofReal (∫ t,f n t ∂Q) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hf n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hfi n)]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => Real.norm_of_nonneg (hf0 n t))
    simp_rw [he]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hmeasure : TendstoInMeasure Q f atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by simpa only [Pi.sub_def,sub_zero] using hLp)
  by_contra hnot
  obtain ⟨s,hs,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ns,hns,hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ms,hms,hAE⟩ := (hmeasure.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hpoint : ∀ᵐ t ∂Q,Tendsto (fun k => g (ns (ms k)) t) atTop (𝓝 0) := by
    filter_upwards [hAE,hcompare] with t ht hc
    have hb := ht.const_mul (C t)
    simp only [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun k => hg0 _ _) (fun k => hc _)
  have hint := tendsto_integral_of_dominated_convergence (fun _ : A => (1 : ℝ))
    (fun k => (hg (ns (ms k))).aestronglyMeasurable)
    (integrable_const 1 : Integrable (fun _ : A => (1 : ℝ)) Q)
    (fun k => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg0 _ _)];exact hg1 _ _)) hpoint
  have hh : ∀ᶠ k in atTop,(∫ t,g (ns (ms k)) t ∂Q) ∈ s := by
    apply (show Tendsto (fun k => ∫ t,g (ns (ms k)) t ∂Q) atTop (𝓝 0) from
      by simpa only [integral_zero] using hint).eventually hs
  obtain ⟨k,hk⟩ := hh.exists
  exact hbad (ms k) hk

end ProSto.Basics
