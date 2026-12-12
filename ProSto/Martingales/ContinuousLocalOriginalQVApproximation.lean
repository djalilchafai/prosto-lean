import ProSto.Martingales.ContinuousLocalStrictPartitionGrid
import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Actual original-space finite quadratic approximations and raw
fixed-time adaptation. Zero horizon is handled directly, rather than by a
nonexistent strict positive-step partition of a singleton. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

def continuousLocal_originalQVApprox {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ := by
  classical
  exact if hT : T=0 then 0 else
    brownianPartitionQuadraticVariation (fun r => M r.toNNReal)
      (bmvarUniformPartition 0 (T : ℝ) (by exact_mod_cast pos_iff_ne_zero.mpr hT) n)

lemma continuousLocal_originalQVApprox_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    continuousLocal_originalQVApprox M 0 n=0 := by
  classical
  simp [continuousLocal_originalQVApprox]

lemma continuousLocal_originalQVApprox_stronglyMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M) (T : ℝ≥0) (n : ℕ) :
    StronglyMeasurable[F T] (continuousLocal_originalQVApprox M T n) := by
  classical
  unfold continuousLocal_originalQVApprox
  split_ifs with hT
  · exact stronglyMeasurable_const
  · let δ := bmvarUniformPartition 0 (T : ℝ) (show (0 : ℝ)<(T : ℝ) by exact_mod_cast pos_iff_ne_zero.mpr hT) n
    change StronglyMeasurable[F T] (brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ)
    unfold brownianPartitionQuadraticVariation
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have hbound (j : ℕ) (hj : j ≤ δ.numSteps) : (δ.point j).toNNReal ≤ T :=
      (continuousLocal_strictPartitionGrid_mono δ hj).trans_eq (continuousLocal_strictPartitionGrid_last δ)
    have h1 := (hm (δ.point (i+1)).toNNReal).mono (F.mono (hbound (i+1) (by have := Finset.mem_range.mp hi;omega)))
    have h0 := (hm (δ.point i).toNNReal).mono (F.mono (hbound i (Finset.mem_range.mp hi).le))
    convert (h1.sub h0).norm.pow 2 using 1

lemma continuousLocal_originalQVApprox_tendstoInMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) (T : ℝ≥0) :
    TendstoInMeasure P (continuousLocal_originalQVApprox M T) atTop (A T) := by
  classical
  by_cases hT : T=0
  · subst T
    have hz : TendstoInMeasure P (fun _ : ℕ => (0 : Ω → ℝ)) atTop (0 : Ω → ℝ) := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    have he0 : continuousLocal_originalQVApprox M 0=(fun _ : ℕ => (0 : Ω → ℝ)) :=
      funext (continuousLocal_originalQVApprox_zero M)
    rw [he0]
    exact TendstoInMeasure.congr_right hA.zero_ae.symm hz
  · have hTp : (0 : ℝ)<(T : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hT
    have hs := (hA.mesh_limit T).comp
      (tendsto_comap_iff.mpr (bmvarUniformPartition_mesh_tendsto 0 (T : ℝ) hTp))
    have heq : continuousLocal_originalQVApprox M T=(fun n =>
        brownianPartitionQuadraticVariation (fun r => M r.toNNReal) (bmvarUniformPartition 0 (T : ℝ) hTp n)) := by
      funext n
      simp only [continuousLocal_originalQVApprox,dite_eq_right hT]
    rw [heq]
    exact hs

end
end ProSto.Martingales
