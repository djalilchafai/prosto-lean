import ProSto.Brownian.DonskerPathMeasureExt
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Prokhorov and finite-cylinder uniqueness: actual tight trajectory laws
whose finite evaluations converge have the corresponding actual weak path
limit. This assembly lemma's interfaces are discharged from iid data in
the final source theorem; they are not final source hypotheses. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_weak_limit_of_tight_finite_evaluations
    (μ : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ)) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (htight : IsTightMeasureSet (Set.range (fun n => (μ n : Measure C(ℝ≥0, ℝ)))))
    (hfinite : ∀ I : Finset ℝ≥0,
      Tendsto (fun n => (μ n).map (donskerFiniteEvaluation I)) atTop
        (𝓝 (W.map (donskerFiniteEvaluation I)))) : Tendsto μ atTop (𝓝 W) := by
  have hset : {((ν : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) | ν ∈ Set.range μ} =
      Set.range (fun n => (μ n : Measure C(ℝ≥0, ℝ))) := by
    ext ν
    constructor
    · rintro ⟨Q,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,⟨n,rfl⟩,rfl⟩
  have ht : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) | ν ∈ Set.range μ} := by
    rw [hset]
    exact htight
  have hcompact := isCompact_closure_of_isTightMeasureSet ht
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (show μ n ∈ Set.range μ from ⟨n,rfl⟩))
  intro ν hν hcluster
  apply Subtype.ext
  apply donsker_continuous_path_measure_ext (ν : Measure C(ℝ≥0, ℝ)) (W : Measure C(ℝ≥0, ℝ))
  intro I
  let g : ProbabilityMeasure C(ℝ≥0, ℝ) → ProbabilityMeasure (EuclideanSpace ℝ I) :=
    fun Q => Q.map (donskerFiniteEvaluation I)
  have hg : Continuous g := ProbabilityMeasure.continuous_map (donskerFiniteEvaluation_continuous I)
  have hcl := hcluster.continuousAt_comp hg.continuousAt
  have hc : ClusterPt (g ν) (Filter.map (g ∘ μ) atTop) := hcl
  have heq : g ν = g W := eq_of_nhds_neBot (ClusterPt.mono hc (hfinite I))
  exact congrArg (fun Q : ProbabilityMeasure (EuclideanSpace ℝ I) => (Q : Measure (EuclideanSpace ℝ I))) heq

end ProSto.Brownian
