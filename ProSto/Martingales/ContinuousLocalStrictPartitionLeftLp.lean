import ProSto.Martingales.ContinuousLocalStrictPartitionGrid
import ProSto.Martingales.ContinuousLocalCompactEvaluationLimit
import ProSto.Martingales.ContinuousLocalRealL2EnergyIdentity

/-! Actual original strict-partition left sums and their L2 classes.
Membership follows from bounded martingale inputs, not a target integral,
isometry or assumed mesh-convergence contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 def continuousLocal_strictPartitionLeftSum {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    {T : ℝ≥0} (δ : IntervalPartition 0 (T : ℝ)) : Ω → ℝ :=
  continuousLocal_gridTransform M (continuousLocal_strictPartitionGrid δ)
    (fun i => M (continuousLocal_strictPartitionGrid δ i)) δ.numSteps

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_strictPartitionLeft_memLp_two (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    {T : ℝ≥0} (δ : IntervalPartition 0 (T : ℝ)) :
    MemLp (continuousLocal_strictPartitionLeftSum M δ) 2 P :=
  continuousLocal_gridTransform_memLp hM _ (continuousLocal_strictPartitionGrid_mono δ) _
    (fun i => hM.stronglyMeasurable _) K K hK hK hbM
    (hbM.mono (fun ω hω i => hω _)) δ.numSteps

def continuousLocal_strictPartitionLeftLp (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    {T : ℝ≥0} (δ : IntervalPartition 0 (T : ℝ)) : Lp ℝ 2 P :=
  (continuousLocal_strictPartitionLeft_memLp_two hM K hK hbM δ).toLp _

def continuousLocal_physicalFixedLeftLp (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (J : ℕ) (T : ℝ≥0) (n : ℕ) : Lp ℝ 2 P :=
  (continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM J n T).toLp _

lemma continuousLocal_physicalFixedLeftLp_tendsto (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (J : ℕ) (T : ℝ≥0)
    (hT : T ≤ (J : ℝ≥0)) (R : Ω → ℝ) (hR2 : MemLp R 2 P)
    (he : R =ᵐ[P] fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc J :
      Ω → C(Icc (0 : ℝ≥0) (J : ℝ≥0),ℝ)) ω ⟨T,⟨bot_le,hT⟩⟩) :
    Tendsto (continuousLocal_physicalFixedLeftLp hM K hK hbM J T) atTop (𝓝 (hR2.toLp R)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => continuousLocal_physicalLeftProcess M J n T)
    (fun n => continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM J n T) R hR2).2
  exact (continuousLocal_physicalLeft_fixedTime_L2_limit hM K hK hbM hc J ⟨T,⟨bot_le,hT⟩⟩ R he).2

end
end ProSto.Martingales
