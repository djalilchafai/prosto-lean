import ProSto.Brownian.BmvarFullSourceTheorem

/-! On one deterministic extracted subsequence, the quadratic-to-maximum
quotient in the total variation proof diverges on the original space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

def IntervalPartition.largestIncrement {u v : ℝ} (δ : IntervalPartition u v)
    (f : ℝ → ℝ) : ℝ :=
  (Finset.range δ.numSteps).sup' ⟨0,Finset.mem_range.mpr δ.numSteps_pos⟩
    (fun i => |f (δ.point (i+1))-f (δ.point i)|)

theorem brownian_variation_subsequence_quotient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (δ : ℕ → IntervalPartition u v) (hmesh : Tendsto (fun n => intervalPartitionMesh (δ n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => intervalPartitionMesh (δ (φ k))) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P,
        let X := fun t : ℝ => B t.toNNReal ω
        let Q := fun k => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) (δ (φ k)) ω
        let M := fun k => (δ (φ k)).largestIncrement X
        let V := fun k => brownianPartitionVariation (fun t => B t.toNNReal) (δ (φ k)) ω
        UniformContinuousOn X (Icc u v) ∧ Tendsto Q atTop (𝓝 (v-u)) ∧
          Tendsto M atTop (𝓝[>] 0) ∧ (∀ k, Q k / M k ≤ V k) ∧
          Tendsto (fun k => Q k / M k) atTop atTop := by
  have hab := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    (bmvar_source_quadratic_limit hB hu δ hmesh).2
  obtain ⟨φ,hφ,hq⟩ := hab.exists_seq_tendsto_ae
  let D := fun k => δ (φ k)
  have hmesh' := hmesh.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,hmesh',?_⟩
  filter_upwards [hq,hB.cont] with ω hω hc
  let f := fun t : ℝ => B t.toNNReal ω
  let Q := fun k => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) (D k) ω
  let M := fun k => (D k).largestIncrement f
  let V := fun k => brownianPartitionVariation (fun t => B t.toNNReal) (D k) ω
  have hfc : ContinuousOn f (Icc u v) := (hc.comp (by fun_prop : Continuous Real.toNNReal)).continuousOn
  have hM : Tendsto M atTop (𝓝 0) :=
    maxPartitionIncrement_tendsto_zero_of_continuousOn_Icc huv.le f hfc
      (fun k i => (D k).point i) (fun k i => (D k).point (i+1)) (fun k => (D k).numSteps)
      (fun k => (D k).numSteps_pos) _ hmesh'
      (fun k i hi => (D k).point_in_interval i hi.le)
      (fun k i hi => (D k).point_in_interval (i+1) hi)
      (fun k i hi => ((D k).strict_mono i hi).le) (fun k i hi => (D k).step_le_mesh i hi)
  have hQ : Tendsto Q atTop (𝓝 (v-u)) := hω
  have hbd (k i) (hi : i ∈ Finset.range (D k).numSteps) :
      |f ((D k).point (i+1))-f ((D k).point i)| ≤ M k := Finset.le_sup' (fun j => |f ((D k).point (j+1))-f ((D k).point j)|) hi
  have hnon (k) : 0 ≤ M k := (abs_nonneg _).trans (hbd k 0 (Finset.mem_range.mpr (D k).numSteps_pos))
  have hz (k) (h : M k = 0) : Q k = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have ha := (hbd k i hi).trans_eq h
    have he := le_antisymm ha (abs_nonneg _)
    change |f _ - f _|^2 = 0
    rw [he]; norm_num
  have hMr : Tendsto M atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hM, by
    filter_upwards [hQ.eventually (lt_mem_nhds (sub_pos.mpr huv))] with k hk
    exact lt_of_le_of_ne (hnon k) (fun he => hk.ne' (hz k he.symm))⟩
  refine ⟨isCompact_Icc.uniformContinuousOn_of_continuous hfc,hQ,hMr,?_,?_⟩
  · intro k
    by_cases h : M k = 0
    · change Q k / M k ≤ V k
      rw [h,div_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact sum_abs_ge_sum_sq_div_of_bound _ (fun i => f ((D k).point (i+1))-f ((D k).point i))
        (lt_of_le_of_ne (hnon k) (Ne.symm h)) (hbd k)
  · change Tendsto (fun k => Q k / M k) atTop atTop
    simpa only [div_eq_mul_inv,Function.comp_apply] using hQ.pos_mul_atTop (sub_pos.mpr huv) (tendsto_inv_nhdsGT_zero.comp hMr)

end ProSto.Brownian
