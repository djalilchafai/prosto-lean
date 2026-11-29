import ProSto.Brownian.QuadraticVariationPoissonNoArrival
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Genuine failure of the claimed QV convergence on every nontrivial source
interval. A positive-probability actual no-arrival event keeps all fine uniform
QV sums away from the proposed deterministic limit; this is not merely failure
of the Gaussian proof's fourth-moment substitution. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem qvCompensatedPoisson_uniform_not_inProbability
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    ¬ TendstoInMeasure qvPoissonProbability
      (fun n => brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal)
        (bmvarUniformPartition u v huv n)) atTop (fun _ => v-u) := by
  intro h
  have hL : 0 < v-u := sub_pos.mpr huv
  have ht : Tendsto (fun n : ℕ => (v-u)^2/((n:ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact Filter.tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop,(v-u)^2/((n:ℝ)+1) < (v-u)/2 :=
    ht.eventually (Iio_mem_nhds (by linarith : (0:ℝ)<(v-u)/2))
  have hlim := (tendstoInMeasure_iff_measureReal_norm.mp h) ((v-u)/2) (by linarith)
  have hb : ∀ᶠ n : ℕ in atTop,Real.exp (-(v.toNNReal:ℝ)) ≤
      qvPoissonProbability.real {ω | (v-u)/2 ≤
        ‖brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal)
          (bmvarUniformPartition u v huv n) ω-(v-u)‖} := by
    filter_upwards [he] with n hn
    rw [← qvPoisson_no_arrival_probability v.toNNReal]
    apply measureReal_mono (μ := qvPoissonProbability) ?_ (measure_ne_top _ _)
    intro ω hω
    change (v-u)/2 ≤ |brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal)
      (bmvarUniformPartition u v huv n) ω-(v-u)|
    rw [qvCompensatedPoisson_uniform_on_no_arrival u v hu huv n ω hω]
    rw [abs_of_nonpos (by push_cast;linarith)]
    push_cast
    linarith
  have hh : Real.exp (-(v.toNNReal:ℝ)) ≤ 0 := ge_of_tendsto hlim hb
  exact (not_le_of_gt (Real.exp_pos _)) hh

theorem qvCompensatedPoisson_uniform_not_L2
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    ¬ Tendsto (fun n => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal)
        (bmvarUniformPartition u v huv n) ω-(v-u)) 2 qvPoissonProbability) atTop (𝓝 0) := by
  intro h
  exact qvCompensatedPoisson_uniform_not_inProbability u v hu huv
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) h)

theorem qvCompensatedPoisson_mesh_not_inProbability
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    ¬ TendstoInMeasure qvPoissonProbability
      (fun δ : IntervalPartition u v => brownianPartitionQuadraticVariation
        (fun t => qvCompensatedPoisson t.toNNReal) δ)
      (comap intervalPartitionMesh (𝓝 0)) (fun _ => v-u) := by
  intro h
  have ht : Tendsto (bmvarUniformPartition u v huv) atTop
      (comap intervalPartitionMesh (𝓝 0)) :=
    tendsto_comap_iff.mpr (bmvarUniformPartition_mesh_tendsto u v huv)
  apply qvCompensatedPoisson_uniform_not_inProbability u v hu huv
  intro ε hε
  exact (h ε hε).comp ht

theorem qvCompensatedPoisson_mesh_not_L2
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    ¬ Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => qvCompensatedPoisson t.toNNReal) δ ω-(v-u))
      2 qvPoissonProbability) (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  intro h
  exact qvCompensatedPoisson_mesh_not_inProbability u v hu huv
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) h)

end ProSto.Brownian
