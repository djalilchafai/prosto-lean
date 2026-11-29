import ProSto.Brownian.ItoSourceRandomDyadicSampling

/-! Bounded random càdlàg processes have actual dyadic left-sampling
approximations in finite time×probability L2. Both joint measurability and
the product almost-everywhere limit are derived. No time-step density,
convergence or joint-measurability contract is a source-level premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_bounded_dyadic_L2_of_joint_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : Measurable (fun p : ℝ≥0 × Ω => H p.1 p.2))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω =>
      H (itoSourceDyadicSampleTime T n p.1) p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  have hs (t : ℝ≥0) : Measurable (H t) := hH.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) :=
    hH.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hL : MemLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)
      (ENNReal.ofReal 2) (itoSourceTimeProbability P T) :=
    MemLp.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hb _ _))
  have ht := ProSto.Martingales.lpSource_dominated_moments_and_Lp
    (fun n (p : ℝ × Ω) => H (itoSourceDyadicSampleTime T n p.1) p.2)
    (fun n => (itoSource_random_dyadic_joint_measurable H hs T n).aestronglyMeasurable)
    (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) (fun _ => C) 2 (by norm_num)
    hL (memLp_const C) (fun _ => hC) (Eventually.of_forall (fun p n => hb _ _))
    (itoSource_random_dyadic_product_ae_of_joint_measurable P H hH hc T)
  have he (n : ℕ) : ((fun p : ℝ × Ω => H (itoSourceDyadicSampleTime T n p.1) p.2) -
      (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)) =
      (fun p : ℝ × Ω => H (itoSourceDyadicSampleTime T n p.1) p.2-H (Real.toNNReal p.1) p.2) := by
    funext p
    rfl
  simpa only [he,ENNReal.ofReal_ofNat] using ht.2

/-- Actual original-space source version. The path hypothesis is only AE,
and raw joint measurability is neither assumed nor silently substituted.
The ordinary fixed-time samples remain the original H. -/
theorem itoSource_bounded_cadlag_dyadic_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω =>
      H (itoSourceDyadicSampleTime T n p.1) p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let G : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else H t ω
  have hmG (t : ℝ≥0) : Measurable (G t) := measurable_const.ite hN (hH t)
  have hcG (ω : Ω) : IsCadlag (fun t => G t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [G,ite_eq_left hω] using
        (continuous_const.isCadlag : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))
    · have hh : IsCadlag (fun t => H t ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa only [G,ite_eq_right hω] using hh
  have hjG : Measurable (fun p : ℝ≥0 × Ω => G p.1 p.2) :=
    itoSource_rightContinuous_joint_measurable G hmG
      (fun ω => (hcG ω).isRightContinuous) id measurable_id
  have hbG (t : ℝ≥0) (ω : Ω) : |G t ω| ≤ C := by
    by_cases hω : ω ∈ N
    · simpa only [G,ite_eq_left hω,abs_zero] using hC
    · simpa only [G,ite_eq_right hω] using hb t ω
  have hlim := itoSource_bounded_dyadic_L2_of_joint_measurable P G hjG
    (Eventually.of_forall hcG) C hC hbG T
  have hn : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hnull)
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P)).ae hn
  have he (n : ℕ) : eLpNorm (fun p : ℝ × Ω =>
      G (itoSourceDyadicSampleTime T n p.1) p.2-G (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T) = eLpNorm (fun p : ℝ × Ω =>
      H (itoSourceDyadicSampleTime T n p.1) p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T) := by
    apply eLpNorm_congr_ae
    filter_upwards [hp] with p hp
    simp only [G,ite_eq_right hp]
  simpa only [he] using hlim

end
end ProSto.Brownian
