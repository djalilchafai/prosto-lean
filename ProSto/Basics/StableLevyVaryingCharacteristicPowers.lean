import ProSto.Basics.StableDomainOfAttractionCharacteristicPowerLimit

/-! Varying block lengths in the original iid walk. Only local logarithms
near 1 are used; the original characteristic function need not be globally
nonzero. This analytic lemma is a prerequisite, not a process limit. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_varying_characteristic_powers (z : ℕ → ℂ) (m : ℕ → ℕ)
    (L : ℂ) (d : ℝ)
    (hz : Tendsto (fun n : ℕ => (n : ℂ)*(z n-1)) atTop (𝓝 L))
    (hm : Tendsto (fun n : ℕ => (m n : ℝ)/(n : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n => (z n)^(m n)) atTop (𝓝 (Complex.exp ((d : ℂ)*L))) := by
  have hlog := Complex.tendsto_nat_mul_log_one_add_of_tendsto hz
  simp only [add_sub_cancel] at hlog
  have hmC : Tendsto (fun n : ℕ => (m n : ℂ)/(n : ℂ)) atTop (𝓝 (d : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_natCast] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hmul := hmC.mul hlog
  have heq : (fun n : ℕ => (m n : ℂ)/(n : ℂ)*((n : ℂ)*Complex.log (z n))) =ᶠ[atTop]
      (fun n => (m n : ℂ)*Complex.log (z n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp (hmul.congr' heq)
  have hsub : Tendsto (fun n : ℕ => z n-1) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,
        Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0))
    have hh := hz.mul hi
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hz1 : Tendsto z atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hsub.add_const 1
  have hnz : ∀ᶠ n in atTop, z n ≠ 0 :=
    hz1.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  apply hexp.congr'
  filter_upwards [hnz] with n hn
  simp only [Function.comp_def,Complex.exp_natCast_mul,Complex.exp_log hn]

end ProSto.Basics
