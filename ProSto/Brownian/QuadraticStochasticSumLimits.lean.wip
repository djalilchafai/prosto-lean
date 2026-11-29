import ProSto.Brownian.QuadraticStochasticSumAlgebra
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Actual mesh-filter convergence of quadratic stochastic sums, obtained
from the source Brownian QV theorem and the exact finite telescopes. The
initial square remains explicit in the correct interval formulas. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem quadraticStochastic_scaled_qv_error_limit (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0≤u) (c : ℝ) :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (c • (fun ω => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω-(v-u))) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (bmvar_source_quadratic_mesh_limit (u := u) (v := v) hB hu)
    (Or.inr (by simp))
  simpa only [eLpNorm_const_smul,mul_zero] using h

theorem brownianQuadraticPartitionLeft_error_limit (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0≤u) :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianQuadraticPartitionLeft B δ ω-
        ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2-(v-u))/2) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  convert quadraticStochastic_scaled_qv_error_limit hB hu (-1/2) using 1
  funext δ
  congr 1
  funext ω
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [brownianQuadraticPartitionLeft_identity]
  ring

theorem brownianQuadraticPartitionRight_error_limit (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0≤u) :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianQuadraticPartitionRight B δ ω-
        ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2+(v-u))/2) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  convert quadraticStochastic_scaled_qv_error_limit hB hu (1/2) using 1
  funext δ
  congr 1
  funext ω
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [brownianQuadraticPartitionRight_identity]
  ring

theorem brownianQuadraticPartitionAverage_error_limit
    {u v : ℝ} :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianQuadraticPartitionAverage B δ ω-
        ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2)/2) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  have hz : eLpNorm (fun _ : Ω => (0:ℝ)) 2 P=0 := eLpNorm_zero
  simpa only [brownianQuadraticPartitionAverage_identity,sub_self,hz] using
    (tendsto_const_nhds : Tendsto (fun _ : IntervalPartition u v => (0:ℝ≥0∞))
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0))

theorem brownianQuadraticPartition_all_three_inProbability (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0≤u) :
    TendstoInMeasure P (brownianQuadraticPartitionLeft B (u := u) (v := v))
      (comap intervalPartitionMesh (𝓝 0))
      (fun ω => ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2-(v-u))/2) ∧
    TendstoInMeasure P (brownianQuadraticPartitionAverage B (u := u) (v := v))
      (comap intervalPartitionMesh (𝓝 0))
      (fun ω => ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2)/2) ∧
    TendstoInMeasure P (brownianQuadraticPartitionRight B (u := u) (v := v))
      (comap intervalPartitionMesh (𝓝 0))
      (fun ω => ((B v.toNNReal ω)^2-(B u.toNNReal ω)^2+(v-u))/2) :=
  ⟨tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (brownianQuadraticPartitionLeft_error_limit hB hu),
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) brownianQuadraticPartitionAverage_error_limit,
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (brownianQuadraticPartitionRight_error_limit hB hu)⟩


theorem brownianQuadraticPartition_memLp (hB : IsBrownianReal B P)
    {u v : ℝ} (δ : IntervalPartition u v) :
    MemLp (brownianQuadraticPartitionLeft B δ) 2 P ∧
    MemLp (brownianQuadraticPartitionAverage B δ) 2 P ∧
    MemLp (brownianQuadraticPartitionRight B δ) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4:ℝ≥0∞)=(2:ℝ≥0∞)*2 by norm_num,ENNReal.mul_inv,
      ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
    <;> norm_num⟩
  have h4 (t : ℝ≥0) : MemLp (B t) 4 P :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)
  constructor
  · unfold brownianQuadraticPartitionLeft quadraticStochasticLeftSum
    exact memLp_finsetSum _ (fun i _ => (h4 (δ.point i).toNNReal).mul
      ((h4 (δ.point (i+1)).toNNReal).sub (h4 (δ.point i).toNNReal)))
  constructor
  · unfold brownianQuadraticPartitionAverage quadraticStochasticAverageSum
    have he (i : ℕ) : MemLp (fun ω =>
        (B (δ.point (i+1)).toNNReal ω+B (δ.point i).toNNReal ω)/2) 4 P := by
      convert ((h4 (δ.point (i+1)).toNNReal).add (h4 (δ.point i).toNNReal)).const_mul (1/2:ℝ) using 1
      funext ω
      simp only [Pi.add_apply]
      ring
    exact memLp_finsetSum _ (fun i _ => (he i).mul
      ((h4 (δ.point (i+1)).toNNReal).sub (h4 (δ.point i).toNNReal)))
  · unfold brownianQuadraticPartitionRight quadraticStochasticRightSum
    exact memLp_finsetSum _ (fun i _ => (h4 (δ.point (i+1)).toNNReal).mul
      ((h4 (δ.point (i+1)).toNNReal).sub (h4 (δ.point i).toNNReal)))

end ProSto.Brownian
