import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Source quadratic variations transport under actual simultaneous path
AE equality, with raw adaptation of the new clock explicitly supplied.
There is no inference of raw filtration equality or adaptation from AE
identity alone. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_actualQV_of_indistinguishable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M N A C : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) (hc : StronglyAdapted F C)
    (heM : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω)
    (heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) :
    IsSourceContinuousQuadraticVariation F P N C := by
  refine { adapted := hc
           continuous_ae := ?_
           zero_ae := ?_
           monotone_ae := ?_
           mesh_limit := ?_ }
  · filter_upwards [hA.continuous_ae,heA] with ω hω he
    exact hω.congr he
  · filter_upwards [hA.zero_ae,heA] with ω hω he
    exact (he 0).symm.trans hω
  · filter_upwards [hA.monotone_ae,heA] with ω hω he
    intro s t hst
    change C s ω ≤ C t ω
    rw [← he s,← he t]
    exact hω hst
  · intro T
    have hleft (δ : IntervalPartition 0 (T : ℝ)) :
        brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ =ᵐ[P]
          brownianPartitionQuadraticVariation (fun r => N r.toNNReal) δ := by
      filter_upwards [heM] with ω hω
      unfold brownianPartitionQuadraticVariation
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only
      rw [hω _,hω _]
    exact TendstoInMeasure.congr hleft (heA.mono (fun ω hω => hω T)) (hA.mesh_limit T)

end
end ProSto.Martingales
