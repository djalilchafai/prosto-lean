import ProSto.Brownian.BmvarUniformPartitions
import ProSto.Brownian.SourceVariationDivergentSubsequence
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Pathwise failure of a left Stieltjes integral for all continuous integrands.
The integrand witnessing unbounded sums may depend on the Brownian trajectory. -/
open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Brownian

def partitionLeftStieltjes {u v : ℝ} (δ : IntervalPartition u v) (b : ℝ → ℝ) :
    (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin δ.numSteps, (b (δ.point (i.val+1)) - b (δ.point i.val)) •
    BoundedContinuousFunction.evalCLM ℝ (δ.point i.val)

theorem partitionLeftStieltjes_apply {u v : ℝ} (δ : IntervalPartition u v)
    (b : ℝ → ℝ) (f : ℝ →ᵇ ℝ) :
    partitionLeftStieltjes δ b f = ∑ i : Fin δ.numSteps,
      (b (δ.point (i.val+1)) - b (δ.point i.val)) * f (δ.point i.val) := by
  simp [partitionLeftStieltjes,ContinuousLinearMap.sum_apply]

theorem partitionLeftStieltjes_norm_lower_bound {u v : ℝ} (δ : IntervalPartition u v)
    (b : ℝ → ℝ) :
    ∑ i : Fin δ.numSteps, |b (δ.point (i.val+1))-b (δ.point i.val)| ≤
      ‖partitionLeftStieltjes δ b‖ := by
  let pt := fun i : Fin δ.numSteps => δ.point i
  let d := fun i : Fin δ.numSteps => b (δ.point (i.val+1))-b (δ.point i.val)
  have hpt : StrictMono pt := by
    intro i j hij
    exact (δ.strict_mono i i.isLt).trans_le (δ.point_monotone (show i.val+1 ≤ j.val from hij))
  let val := fun i : Fin δ.numSteps => if 0 ≤ d i then (1:ℝ) else -1
  let f : Fin δ.numSteps →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨val,continuous_of_discreteTopology⟩
  have hf : ‖f‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro i
    change ‖if 0 ≤ d i then (1:ℝ) else -1‖ ≤ 1
    split <;> norm_num
  obtain ⟨g,hg,he⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    ((continuous_of_discreteTopology (f := pt)).isClosedEmbedding hpt.injective)
  have hsat : partitionLeftStieltjes δ b g = ∑ i, |d i| := by
    rw [partitionLeftStieltjes_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hv : g (pt i) = val i := congrFun he i
    change d i * g (pt i) = |d i|
    rw [hv]
    by_cases hi : 0 ≤ d i
    · simp [val,hi,abs_of_nonneg hi]
    · simp [val,hi,abs_of_neg (lt_of_not_ge hi)]
  calc
    (∑ i, |d i|) ≤ ‖partitionLeftStieltjes δ b g‖ := by
      rw [hsat,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    _ ≤ ‖partitionLeftStieltjes δ b‖ * ‖g‖ := (partitionLeftStieltjes δ b).le_opNorm g
    _ ≤ ‖partitionLeftStieltjes δ b‖ := mul_le_of_le_one_right (partitionLeftStieltjes δ b).opNorm_nonneg (hg ▸ hf)

theorem brownian_pathwise_stieltjes_obstruction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (δ : ℕ → IntervalPartition u v) (hmesh : Tendsto (fun k => intervalPartitionMesh (δ k)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ f : ℝ →ᵇ ℝ, ∀ C : ℝ, ∃ k : ℕ,
      C < |partitionLeftStieltjes (δ k) (fun t => B t.toNNReal ω) f| := by
  obtain ⟨φ,_,hφ⟩ := brownian_variation_divergent_subsequence_of_mesh_tendsto_zero hB hu huv δ hmesh
  filter_upwards [hφ] with ω hω
  let b := fun t : ℝ => B t.toNNReal ω
  by_contra! hh
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun k => partitionLeftStieltjes (δ k) b)
    (fun f => by obtain ⟨c,hc⟩ := hh f; exact ⟨c,fun k => hc k⟩)
  obtain ⟨k,hk⟩ := (hω.eventually_gt_atTop C).exists
  have hle := partitionLeftStieltjes_norm_lower_bound (δ (φ k)) b
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => |b ((δ (φ k)).point (i+1))-b ((δ (φ k)).point i)|)] at hle
  exact (not_lt_of_ge (hle.trans (hC (φ k)))) hk

end ProSto.Brownian
