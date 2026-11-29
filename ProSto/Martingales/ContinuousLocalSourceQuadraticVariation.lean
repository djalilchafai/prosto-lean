import ProSto.Martingales.ContinuousLocalSourceDefinitions
import ProSto.Brownian.BmvarUniformPartitions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.DenseEmbedding

/-! An actual continuous quadratic-variation interface and its uniqueness.
Every deterministic physical mesh is used. Existence for all continuous
local martingales, and equivalence with the intrinsic compensated-square
interface, are NOT asserted by these prerequisite results. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {M A C : ℝ≥0 → Ω → ℝ}

structure IsSourceContinuousQuadraticVariation (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted F A
  continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)
  zero_ae : A 0 =ᵐ[P] (fun _ => (0 : ℝ))
  monotone_ae : ∀ᵐ ω ∂P, Monotone (fun t => A t ω)
  mesh_limit : ∀ T : ℝ≥0, TendstoInMeasure P
    (fun δ : IntervalPartition 0 (T : ℝ) =>
      brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ)
    (comap intervalPartitionMesh (𝓝 0)) (A T)

lemma IsSourceContinuousQuadraticVariation.unique_at
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hC : IsSourceContinuousQuadraticVariation F P M C) (T : ℝ≥0) : A T =ᵐ[P] C T := by
  by_cases hT : T=0
  · subst T
    exact hA.zero_ae.trans hC.zero_ae.symm
  · have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hT
    have hseq : Tendsto (bmvarUniformPartition 0 (T : ℝ) hTp) atTop
        (comap intervalPartitionMesh (𝓝 0)) :=
      tendsto_comap_iff.mpr (bmvarUniformPartition_mesh_tendsto 0 (T : ℝ) hTp)
    exact tendstoInMeasure_ae_unique ((hA.mesh_limit T).comp hseq) ((hC.mesh_limit T).comp hseq)

/-- Uniqueness is simultaneous on actual continuous AE paths. No completion
of the original space is needed and no pointwise modification is asserted. -/
theorem IsSourceContinuousQuadraticVariation.indistinguishable
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hC : IsSourceContinuousQuadraticVariation F P M C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω=C t ω := by
  have he : ∀ᵐ ω ∂P, ∀ n : ℕ,
      A (TopologicalSpace.denseSeq ℝ≥0 n) ω=C (TopologicalSpace.denseSeq ℝ≥0 n) ω :=
    ae_all_iff.mpr (fun n => hA.unique_at hC _)
  filter_upwards [he,hA.continuous_ae,hC.continuous_ae] with ω he hAc hCc
  have hh := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hAc hCc (funext he)
  exact congrFun hh

end
end ProSto.Martingales
