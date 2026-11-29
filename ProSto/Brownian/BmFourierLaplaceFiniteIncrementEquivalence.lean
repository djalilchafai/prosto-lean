import ProSto.Brownian.BmFourierLaplaceNaturalIncrementBridge
import ProSto.Brownian.FilteredStationaryIncrementFiniteLaw
import ProSto.Brownian.BmdmSourceIncrementMoments

/-! Original finite independent increments and full natural-past increment
independence, with the source Gaussian laws and path assumptions retained. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceBrownian_filtered_hasIndepIncrements
    (hB : IsSourceFilteredBrownianFromStart d P F B) : HasIndepIncrements B P := by
  intro n u hu
  have hh := filtered_stationary_increment_finite_law P F B hB.adapted
    (sourceBrownianGaussian d) hB.increment_indep_le
    (fun s t hst => (hB.increment_law_le s t hst).map_eq)
    0 Set.univ MeasurableSet.univ (by simp) u hu
  have hl : HasLaw (fun ω (i : Fin n) => B (u i.succ) ω-B (u i.castSucc) ω)
      (Measure.pi (fun i : Fin n => sourceBrownianGaussian d (u i.succ-u i.castSucc))) P := by
    simpa only [zero_add, ProbabilityTheory.cond, measure_univ, inv_one,
      Measure.restrict_univ, one_smul] using hh
  exact (iIndepFun_iff_hasLaw_pi_pi (fun i : Fin n =>
    hB.increment_law_le _ _ (hu (Fin.castSucc_le_succ i)))).mpr hl

theorem sourceBrownian_natural_from_finite
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P) :
    IsSourceFilteredBrownianFromStart d P (Filtration.natural B (fun r => (hm r).stronglyMeasurable)) B := by
  refine ⟨?_, hc, fun s t hst => hl s t hst.le, ?_⟩
  · intro r
    exact (Filtration.stronglyAdapted_natural (fun r => (hm r).stronglyMeasurable) r).measurable
  · intro s t hst
    exact sourceBrownian_independent_increments_natural P B hm h0 hi hl s t hst.le

end ProSto.Brownian
