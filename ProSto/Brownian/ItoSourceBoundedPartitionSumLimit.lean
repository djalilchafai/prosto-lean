import ProSto.Brownian.ItoSourcePartitionFiniteFamily
import ProSto.Brownian.ItoSourceBoundedPartitionDensity
import ProSto.Brownian.ItoSourceLocalHorizonCompatibility
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded primitive source inputs give genuine original left stochastic
sum convergence for every deterministic mesh-to-zero partition sequence.
The actual step-input L2 approximation is derived, not supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceIto_bounded_partition_sum_L2
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0)
    (π : ℕ → SourceItoDeterministicPartition T) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => (π n).stochasticSum (fun t ω => B t ω j) H ω-
      sourceItoLocalIntegral hB j H hH hc T ω) 2 P) atTop (𝓝 0) := by
  have hm (t : ℝ≥0) : Measurable (H t) := (hH t).mono (F.le t) le_rfl
  have hH2 (t : ℝ≥0) : MemLp (H t) 2 P :=
    MemLp.of_bound (hm t).aestronglyMeasurable C (Eventually.of_forall (fun ω => hb t ω))
  have htime := itoSourceTimeProbability_aemeasurable P H hm hc T
  have hE : itoSourceExpectedEnergy P H T < ∞ := by
    apply (itoSourceExpectedEnergy_iff_memLp P H hm hc T).mpr
    exact MemLp.of_bound htime.aestronglyMeasurable C (Eventually.of_forall (fun p => hb _ _))
  let a (n : ℕ) := (π n).intervalFamily H hH hH2
  have hDense := itoSource_bounded_cadlag_partition_L2 P H hm hc C hC hb T π hmesh
  have hClass := sourceItoLocalIntegral_horizon_class hB j H hH hc T hE
  have hLp : Tendsto (fun n => (a n).integralLp hB j) atTop
      (𝓝 (sourceItoIntegralLp hB j H hH hc T hE)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have he (n : ℕ) : edist ((a n).integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE)=
        eLpNorm (fun p : ℝ × Ω => (π n).stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2)
          2 (itoSourceTimeProbability P T) :=
      (π n).intervalFamily_completed_edist hB j H hH hc hH2 hE
    simpa only [he] using hDense
  have heq (n : ℕ) : edist ((a n).integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE)=
      eLpNorm (fun ω => (π n).stochasticSum (fun t ω => B t ω j) H ω-
        sourceItoLocalIntegral hB j H hH hc T ω) 2 P := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    have ha : ((a n).integralLp hB j : Ω → ℝ) =ᵐ[P] (a n).sum (B := B) j :=
      ((a n).sum_memLp hB j).coeFn_toLp
    filter_upwards [ha,hClass] with ω haω hcω
    simp only [Pi.sub_apply]
    rw [haω,← hcω]
    exact congrArg (fun x : ℝ => x-sourceItoLocalIntegral hB j H hH hc T ω)
      ((π n).intervalFamily_sum H hH hH2 j ω)
  simpa only [heq] using tendsto_iff_edist_tendsto_0.mp hLp

theorem sourceIto_bounded_partition_sum_inMeasure
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0)
    (π : ℕ → SourceItoDeterministicPartition T) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => (π n).stochasticSum (fun t ω => B t ω j) H) atTop
      (sourceItoLocalIntegral hB j H hH hc T) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hh := sourceIto_bounded_partition_sum_L2 hB j H hH hc C hC hb T π hmesh
  have he (n : ℕ) : ((π n).stochasticSum (fun t ω => B t ω j) H-sourceItoLocalIntegral hB j H hH hc T)=
      (fun ω => (π n).stochasticSum (fun t ω => B t ω j) H ω-sourceItoLocalIntegral hB j H hH hc T ω) := rfl
  simpa only [he] using hh

end
end ProSto.Brownian
