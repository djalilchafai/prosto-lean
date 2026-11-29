import ProSto.Brownian.BmdmSourceIncrementMoments

/-! The original coordinate conditional means, with integrability derived
from the initial value rather than an endpoint contract. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownianFromStart.coordinate_conditional_mean
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (h0 : Integrable (fun ω => B 0 ω j) P) (s t : ℝ≥0) (hst : s ≤ t) :
    P[(fun ω => B t ω j) | F s] =ᵐ[P] fun ω => B s ω j := by
  let D := fun ω => B t ω-B s ω
  have hD : Measurable D := ((hB.adapted t).mono (F.le t) le_rfl).sub
    ((hB.adapted s).mono (F.le s) le_rfl)
  have hcoord : StronglyMeasurable[MeasurableSpace.comap D inferInstance]
      (fun ω => B t ω j-B s ω j) :=
    ((measurable_pi_apply j).comp (comap_measurable D)).stronglyMeasurable
  have hMean : (∫ ω, (B t ω j-B s ω j) ∂P)=0 := by
    rw [(hB.coordinate_increment_law s t hst j).integral_eq, integral_id_gaussianReal]
  exact coordinate_conditional_expectation_of_independent_increment P (F s) (F.le s)
    (fun ω => B s ω j) (fun ω => B t ω j)
    (((measurable_pi_apply j).comp (hB.adapted s)).stronglyMeasurable)
    (hB.coordinate_integrable_of_initial j h0 s)
    ((hB.coordinate_increment_memLp s t hst j).integrable (by norm_num))
    (MeasurableSpace.comap D inferInstance) hD.comap_le hcoord
    (hB.increment_indep_le s t hst) hMean

theorem IsSourceFilteredBrownianFromStart.coordinate_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (h0 : Integrable (fun ω => B 0 ω j) P) :
    Martingale (fun t ω => B t ω j) F P := by
  refine ⟨fun t => ((measurable_pi_apply j).comp (hB.adapted t)).stronglyMeasurable, ?_⟩
  exact fun s t hst => hB.coordinate_conditional_mean j h0 s t hst

end ProSto.Brownian
