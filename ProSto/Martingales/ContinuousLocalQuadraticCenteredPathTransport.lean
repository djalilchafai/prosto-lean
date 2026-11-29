import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Actual quadratic sums are unchanged by an arbitrary finite random
initial shift, without a moment or independence assumption. This exact
finite algebra transports the constructed centered auxiliary clock to the
original uncentered source paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_actualQV_of_centered_paths {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M X A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P X A)
    (he : ∀ᵐ ω ∂P, ∀ t, M t ω-M 0 ω=X t ω) :
    IsSourceContinuousQuadraticVariation F P M A := by
  refine { adapted := hA.adapted
           continuous_ae := hA.continuous_ae
           zero_ae := hA.zero_ae
           monotone_ae := hA.monotone_ae
           mesh_limit := ?_ }
  intro T
  have hleft (δ : IntervalPartition 0 (T : ℝ)) :
      brownianPartitionQuadraticVariation (fun r => X r.toNNReal) δ =ᵐ[P]
        brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ := by
    filter_upwards [he] with ω hω
    unfold brownianPartitionQuadraticVariation
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [← hω ((δ.point (i+1)).toNNReal),← hω ((δ.point i).toNNReal)]
    have heq : (M (δ.point (i+1)).toNNReal ω-M 0 ω)-
        (M (δ.point i).toNNReal ω-M 0 ω)=M (δ.point (i+1)).toNNReal ω-M (δ.point i).toNNReal ω := by ring
    rw [heq]
  exact TendstoInMeasure.congr hleft EventuallyEq.rfl (hA.mesh_limit T)

end
end ProSto.Martingales
