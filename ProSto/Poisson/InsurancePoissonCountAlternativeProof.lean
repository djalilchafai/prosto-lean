import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.PpsSourceLongTimeStrongLaw
/-! Exam2025:391–392, printed alternative actual arrival-clock proof.
The arrival brackets, waiting-time strong law, count nonexplosion and inverse
clock ratio are derived from the primitive original insurance model, on the
same probability space. The subsequent CF calculation394–403 is separate.
Unimported pending independent source/code review. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem InsurancePoissonRuinDriftModel.count_alternative_clock_proof
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t) ≤ (t:ℝ) ∧
        (t:ℝ) ≤ sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t+1)) ∧
      Tendsto (fun n : ℕ => sourcePoissonArrival (fun i => E i ω) n/(n:ℝ)) atTop (𝓝 (1/rate)) ∧
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop ∧
      Tendsto (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t:ℝ)/(t:ℝ)) atTop (𝓝 rate) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent,
    sourcePoisson_arrival_ratio_ae P E h.wait_measurable rate h.rate_pos h.wait_law h.wait_independent]
    with ω hw hT
  refine ⟨?_,hT,sourcePoissonCount_tendsto_atTop _ hw.1 hw.2,?_⟩
  · intro t
    have hb := (sourcePoissonCount_eq_iff_bracket _ t t.prop hw.1 hw.2 _).mp rfl
    exact ⟨hb.1,hb.2.le⟩
  · simpa only [one_div,inv_inv] using
      sourcePoissonCount_ratio_of_arrival_ratio _ hw.1 hw.2 (1/rate) (one_div_pos.mpr h.rate_pos) hT

end ProSto.Poisson
