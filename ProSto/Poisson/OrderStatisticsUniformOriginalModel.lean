import ProSto.Poisson.PoissonUniformOrderStatisticDensity
import Mathlib.Probability.HasLaw

/-! Actual finite uniform samples and their sorted order statistics on the
original probability space. The uniform law on the closed interval is the
accepted open-interval law, with their equality already proved by null
endpoints. Index `0` denotes the printed first order statistic. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniform {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (ω : Ω) : Fin n → ℝ := poissonUniformSort n (fun i => X i ω)

theorem orderStatisticsUniform_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i)) :
    Measurable (orderStatisticsUniform X) :=
  (poissonUniformSort_measurable n).comp (measurable_pi_iff.mpr hm)

theorem orderStatisticsUniform_monotone {Ω : Type*} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ω : Ω) : Monotone (orderStatisticsUniform X ω) :=
  poissonUniformSort_monotone n _

theorem orderStatisticsUniform_original_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    HasLaw (orderStatisticsUniform X) (poissonUniformOrderStatisticLaw n 1) P := by
  have hm : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_iff.mpr
    (fun i => (hl i).aemeasurable)
  have hj := hi.map_fun_eq_pi_map (fun i => (hl i).aemeasurable)
  have hp : P.map (fun ω i => X i ω) =
      Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw 1) := by
    simpa only [(funext fun i => (hl i).map_eq)] using hj
  refine ⟨(poissonUniformSort_measurable n).comp_aemeasurable hm, ?_⟩
  change P.map (poissonUniformSort n ∘ (fun ω i => X i ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (poissonUniformSort_measurable n).aemeasurable hm,
    hp]
  rfl

theorem orderStatisticsUniform_original_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    HasLaw (orderStatisticsUniform X)
      (volume.withDensity (poissonUniformOrderDensity n 1)) P := by
  rw [← poisson_uniform_order_statistic_density n 1 (by norm_num)]
  exact orderStatisticsUniform_original_joint_law P X hi hl

theorem orderStatisticsUniform_original_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    ∀ᵐ ω ∂P, StrictMono (orderStatisticsUniform X ω) := by
  have hm : AEMeasurable (fun ω i => X i ω) P :=
    aemeasurable_pi_iff.mpr (fun i => (hl i).aemeasurable)
  have hj := hi.map_fun_eq_pi_map (fun i => (hl i).aemeasurable)
  have hp : P.map (fun ω i => X i ω) =
      Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw 1) := by
    simpa only [(funext fun i => (hl i).map_eq)] using hj
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := poisson_product_coordinates_no_ties n (poissonUniformIntervalLaw 1)
  rw [← hp] at h
  have hme : MeasurableSet {w : Fin n → ℝ | Function.Injective w} := by
    change MeasurableSet {w : Fin n → ℝ | ∀ i j, w i = w j → i = j}
    simp only [← Set.iInter_ofPred]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    by_cases hij : i = j
    · simp [hij]
    · simpa only [hij, imp_false, Set.compl_ofPred] using
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  have ha := (ae_map_iff hm hme).mp h
  exact ha.mono fun ω hω => poissonUniformSort_strictMono n _ hω

end ProSto.Poisson
