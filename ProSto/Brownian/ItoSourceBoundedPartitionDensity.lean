import ProSto.Brownian.ItoSourcePartitionLeftSampling
import ProSto.Brownian.ItoSourceBoundedDyadicDensity

/-! Genuine time×probability L2 convergence of arbitrary deterministic
mesh-to-zero left step samplers for bounded adapted càdlàg inputs.
The raw samples are the original fixed-time values; no joint raw
measurability or approximation contract is imposed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_partition_product_ae_of_joint_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : Measurable (fun p : ℝ≥0 × Ω => H p.1 p.2))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (π : ℕ → SourceItoDeterministicPartition T) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    ∀ᵐ p ∂itoSourceTimeProbability P T,
      Tendsto (fun n => (π n).stepIntegrand H p.1 p.2) atTop (𝓝 (H (Real.toNNReal p.1) p.2)) := by
  have hs (t : ℝ≥0) : Measurable (H t) := hH.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) :=
    hH.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet {p : ℝ × Ω | Tendsto (fun n => (π n).stepIntegrand H p.1 p.2) atTop
      (𝓝 (H (Real.toNNReal p.1) p.2))} :=
    measurableSet_tendsto_fun (fun n => (π n).stepIntegrand_measurable H hs) hm
  have hfiber : ∀ᵐ ω ∂P, ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => (π n).stepIntegrand H r ω) atTop (𝓝 (H (Real.toNNReal r) ω)) := by
    filter_upwards [hc] with ω hω
    exact SourceItoDeterministicPartition.cadlag_step_time_ae π hmesh (fun t => H t ω) hω
  exact (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hfiber)

lemma itoSource_bounded_partition_L2_of_joint_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : Measurable (fun p : ℝ≥0 × Ω => H p.1 p.2))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0)
    (π : ℕ → SourceItoDeterministicPartition T) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω => (π n).stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2)
      2 (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  have hs (t : ℝ≥0) : Measurable (H t) := hH.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) :=
    hH.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hL : MemLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)
      (ENNReal.ofReal 2) (itoSourceTimeProbability P T) :=
    MemLp.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hb _ _))
  have hd := ProSto.Martingales.lpSource_dominated_moments_and_Lp
    (fun n (p : ℝ × Ω) => (π n).stepIntegrand H p.1 p.2)
    (fun n => ((π n).stepIntegrand_measurable H hs).aestronglyMeasurable)
    (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) (fun _ => C) 2 (by norm_num)
    hL (memLp_const C) (fun _ => hC)
    (Eventually.of_forall (fun p n => (π n).stepIntegrand_abs_le H C hC hb _ _))
    (itoSource_partition_product_ae_of_joint_measurable P H hH hc T π hmesh)
  have he (n : ℕ) : ((fun p : ℝ × Ω => (π n).stepIntegrand H p.1 p.2)-
      (fun p => H (Real.toNNReal p.1) p.2))=
      (fun p => (π n).stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2) := rfl
  simpa only [he,ENNReal.ofReal_ofNat] using hd.2

theorem itoSource_bounded_cadlag_partition_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0)
    (π : ℕ → SourceItoDeterministicPartition T) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω => (π n).stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2)
      2 (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let G : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else H t ω
  have hmG (t : ℝ≥0) : Measurable (G t) := measurable_const.ite hN (hH t)
  have hcG (ω : Ω) : IsCadlag (fun t => G t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [G,ite_eq_left hω] using (continuous_const.isCadlag : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))
    · have hh : IsCadlag (fun t => H t ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa only [G,ite_eq_right hω] using hh
  have hjG : Measurable (fun p : ℝ≥0 × Ω => G p.1 p.2) :=
    itoSource_rightContinuous_joint_measurable G hmG (fun ω => (hcG ω).isRightContinuous) id measurable_id
  have hbG (t : ℝ≥0) (ω : Ω) : |G t ω| ≤ C := by
    by_cases hω : ω ∈ N
    · simpa only [G,ite_eq_left hω,abs_zero] using hC
    · simpa only [G,ite_eq_right hω] using hb t ω
  have hlim := itoSource_bounded_partition_L2_of_joint_measurable P G hjG (Eventually.of_forall hcG) C hC hbG T π hmesh
  have hn : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hnull)
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P)).ae hn
  have he (n : ℕ) : eLpNorm (fun p : ℝ × Ω => (π n).stepIntegrand G p.1 p.2-G (Real.toNNReal p.1) p.2)
      2 (itoSourceTimeProbability P T)=
      eLpNorm (fun p : ℝ × Ω => (π n).stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2)
      2 (itoSourceTimeProbability P T) := by
    apply eLpNorm_congr_ae
    filter_upwards [hp] with p hω
    simp only [SourceItoDeterministicPartition.stepIntegrand,itoSourceElementaryCadlagIntegrand,G,ite_eq_right hω]
  simpa only [he] using hlim

end
end ProSto.Brownian
