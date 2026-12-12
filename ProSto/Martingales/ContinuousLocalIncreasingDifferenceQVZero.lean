import ProSto.Martingales.ContinuousLocalIncreasingDifferenceVariation
import ProSto.Martingales.ContinuousLocalOriginalQVApproximation

/-! Every actual source-QV clock of an adapted difference of continuous
increasing paths is zero. This follows from the deterministic vanishing
quadratic sums and uniqueness in measure, not a supplied zero-QV contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_increasingDifference_actualQV_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (A C V : ℝ≥0 → Ω → ℝ)
    (hd : StronglyAdapted F (fun t ω => A t ω-C t ω))
    (ha : ∀ ω, Continuous (fun t => A t ω)) (hc : ∀ ω, Continuous (fun t => C t ω))
    (hma : ∀ ω, Monotone (fun t => A t ω)) (hmc : ∀ ω, Monotone (fun t => C t ω))
    (hV : IsSourceContinuousQuadraticVariation F P (fun t ω => A t ω-C t ω) V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, V t ω=0 := by
  classical
  let D : ℝ≥0 → Ω → ℝ := fun t ω => A t ω-C t ω
  have hat (T : ℝ≥0) : V T =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hpath : ∀ᵐ ω ∂P, Tendsto (fun n => continuousLocal_originalQVApprox D T n ω) atTop (𝓝 0) := by
      apply Eventually.of_forall
      intro ω
      by_cases hT : T=0
      · subst T
        simpa only [continuousLocal_originalQVApprox_zero, Pi.zero_apply] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · have hTp : (0 : ℝ)<(T : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hT
        have hh := continuousLocal_increasingDifference_uniform_quadratic_zero
          (fun t => A t ω) (fun t => C t ω) (ha ω) (hc ω) (hma ω) (hmc ω) T hTp
        simpa only [continuousLocal_originalQVApprox,dite_eq_right hT,D,
          ProSto.Brownian.brownianPartitionQuadraticVariation] using hh
    have hm (n : ℕ) : AEStronglyMeasurable (continuousLocal_originalQVApprox D T n) P :=
      ((continuousLocal_originalQVApprox_stronglyMeasurable F D hd T n).mono (F.le T)).aestronglyMeasurable
    exact tendstoInMeasure_ae_unique (continuousLocal_originalQVApprox_tendstoInMeasure hV T)
      (tendstoInMeasure_of_tendsto_ae hm hpath)
  have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, V (TopologicalSpace.denseSeq ℝ≥0 q) ω=0 :=
    ae_all_iff.mpr (fun q => hat _)
  filter_upwards [hall,hV.continuous_ae] with ω hω hcω
  have he := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hcω continuous_const (funext hω)
  exact congrFun he

end
end ProSto.Martingales
