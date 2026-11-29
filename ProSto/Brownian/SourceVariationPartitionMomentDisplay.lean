import ProSto.Brownian.BmvarSourceMeshLimit
import ProSto.Brownian.QuadraticVariationFourthMomentBound

/-! Original Brownian partition moments in each line of the finite quadratic-variation calculation. -/
open ProbabilityTheory MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem brownian_partition_moment_display {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) (δ : IntervalPartition u v) :
    let X := fun i ω => B (δ.point (i+1)).toNNReal ω - B (δ.point i).toNNReal ω
    let dt := fun i => δ.point (i+1)-δ.point i
    let Q := brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ
    let n := δ.numSteps
    (∀ i ∈ Finset.range n, ∫ ω, |X i ω|^4 ∂P = 3*(dt i)^2) ∧
    (∀ j ∈ Finset.range n, ∀ i ∈ Finset.range j,
      ∫ ω, |X i ω|^2 * |X j ω|^2 ∂P = dt i * dt j) ∧
    (∫ ω, (Q ω)^2 ∂P) = (∑ i ∈ Finset.range n, ∫ ω, |X i ω|^4 ∂P) +
      2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ∫ ω, |X i ω|^2 * |X j ω|^2 ∂P ∧
    (∫ ω, (Q ω)^2 ∂P) = 3*(∑ i ∈ Finset.range n, (dt i)^2) +
      2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j ∧
    (∫ ω, (Q ω)^2 ∂P) = 2*(∑ i ∈ Finset.range n, (dt i)^2)+(v-u)^2 ∧
    (∫ ω, Q ω ∂P) = v-u ∧
    (∫ ω, (Q ω-(v-u))^2 ∂P) = 2*(∑ i ∈ Finset.range n,(dt i)^2) := by
  let X := fun i ω => B (δ.point (i+1)).toNNReal ω - B (δ.point i).toNNReal ω
  let dt := fun i => δ.point (i+1)-δ.point i
  let Q := brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ
  let n := δ.numSteps
  haveI : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have law (i) : HasLaw (X i) (gaussianReal 0 (dt i).toNNReal) P :=
    bmvar_partition_increment_law hB δ hu i
  have hn (i) : 0 ≤ dt i := sub_nonneg.mpr (δ.point_monotone (Nat.le_succ _))
  have hs (i) : Integrable (fun ω => |X i ω|^2) P := (law i).hasGaussianLaw.memLp_two.integrable_norm_pow (by norm_num)
  have h4 (i) : Integrable (fun ω => |X i ω|^4) P := ((law i).hasGaussianLaw.memLp (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).integrable_norm_pow (by norm_num)
  have v2 (i) : (∫ ω, |X i ω|^2 ∂P) = dt i := by
    have hv := (law i).variance_eq.trans variance_id_gaussianReal
    rw [variance_eq_sub (law i).hasGaussianLaw.memLp_two,(law i).integral_eq,integral_id_gaussianReal] at hv
    simpa [abs_pow,Real.toNNReal_of_nonneg (hn i)] using hv
  have v4 (i) : (∫ ω, |X i ω|^4 ∂P) = 3*(dt i)^2 := by
    have hid : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := by simp
    have hsc := sqrt_mul_standard_gaussian_hasLaw (gaussianReal 0 1) id hid (dt i) (hn i)
    have he := (law i).identDistrib hsc
    have hi := (he.comp (show Measurable (fun x : ℝ => x^4) by fun_prop)).integral_eq
    have ha (x : ℝ) : |x|^4 = x^4 := by rw [show 4=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
    simp_rw [ha]
    exact hi.trans (scaled_standard_gaussian_fourth_moment (gaussianReal 0 1) id hid (dt i) (hn i))
  have cross (j) (hj : j ∈ Finset.range n) (i) (hi : i ∈ Finset.range j) :
      Integrable (fun ω => |X i ω|^2*|X j ω|^2) P ∧
      (∫ ω, |X i ω|^2*|X j ω|^2 ∂P) = dt i * dt j := by
    let a : Fin n := ⟨i,lt_trans (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)⟩
    let b : Fin n := ⟨j,Finset.mem_range.mp hj⟩
    have hi' := (bmvar_partition_increment_independent hB δ n).indepFun
      (show a ≠ b from fun h => (Finset.mem_range.mp hi).ne (congrArg Fin.val h))
    simpa only [v2] using independent_square_cross_expectation P (X i) (X j) hi' (hs i) (hs j)
  have he := integral_quadratic_variation_sum_square P X n (fun i _ => h4 i)
    (fun j hj i hi => (cross j hj i hi).1)
  have he' : (∫ ω, Q ω^2 ∂P) = 3*(∑ i ∈ Finset.range n, (dt i)^2) +
      2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j := by
    rw [show (∫ ω,Q ω^2 ∂P) = _ from he]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => v4 i)
    · congr 1
      exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => (cross j hj i hi).2
  have he'' := quadratic_variation_second_moment_of_gaussian_independent_increments X dt n
    (bmvar_partition_increment_independent hB δ) (fun i _ => hn i) (fun i _ => law i) u v δ.step_sum
  have hmean : (∫ ω, Q ω ∂P) = v-u := by
    change (∫ ω, ∑ i ∈ Finset.range n, |X i ω|^2 ∂P) = v-u
    rw [integral_finsetSum _ (fun i _ => hs i)]
    simpa only [v2] using δ.step_sum
  have hmem : MemLp Q 2 P := by
    change MemLp (fun ω => ∑ i ∈ Finset.range n, |X i ω|^2) 2 P
    apply memLp_finsetSum
    exact fun i _ => qv_square_memLp_two ((law i).hasGaussianLaw.memLp (by norm_num))
  have hv := variance_eq_sub hmem
  have hvar := variance_eq_integral hmem.aemeasurable
  refine ⟨fun i _ => v4 i,fun j hj i hi => (cross j hj i hi).2,he,he',he'',hmean,?_⟩
  change (∫ ω,(Q ω-(v-u))^2 ∂P) = _
  rw [hmean] at hv hvar
  rw [← hvar,hv]
  simp only [Pi.pow_apply]
  rw [show (∫ ω,Q ω^2 ∂P) = _ from he'']
  ring

end ProSto.Brownian
