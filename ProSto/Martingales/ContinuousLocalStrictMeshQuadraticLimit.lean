import ProSto.Martingales.ContinuousLocalStrictMeshLeftLpLimit

/-! Actual strict-partition quadratic sums converge in L2, by their exact
finite algebra and the derived left-sum mesh limit. The identification with
a compact completion is an internal interface discharged by the primitive
bounded source construction in the next module. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_strictMeshQuadratic_L2_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (J : ℕ) (T : ℝ≥0)
    (hT : T ≤ (J : ℝ≥0)) (R : Ω → ℝ) (hR2 : MemLp R 2 P)
    (he : R =ᵐ[P] fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc J :
      Ω → C(Icc (0 : ℝ≥0) (J : ℝ≥0),ℝ)) ω ⟨T,⟨bot_le,hT⟩⟩) :
    Tendsto (fun δ : IntervalPartition 0 (T : ℝ) => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ ω-
        ((M T ω)^2-(M 0 ω)^2-2*R ω)) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun δ : IntervalPartition 0 (T : ℝ) => continuousLocal_strictPartitionLeftSum M δ)
    (continuousLocal_strictPartitionLeft_memLp_two hM K hK hbM) R hR2).1
      (continuousLocal_strictMeshLeftLp_limit hM K hK hbM hc J T hT R hR2 he)
  have heq (δ : IntervalPartition 0 (T : ℝ)) :
      (fun ω => brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ ω-
        ((M T ω)^2-(M 0 ω)^2-2*R ω))=
      (-2 : ℝ) • (continuousLocal_strictPartitionLeftSum M δ-R) := by
    funext ω
    rw [continuousLocal_strictPartition_quadratic_identity M δ ω]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,continuousLocal_strictPartitionLeftSum]
    ring
  have hm := ENNReal.Tendsto.const_mul (a := ‖(-2 : ℝ)‖ₑ) hl (Or.inr (by simp))
  simpa only [heq,eLpNorm_const_smul,mul_zero] using hm

end
end ProSto.Martingales
