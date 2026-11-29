import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Finite products of varying real probability laws converge weakly.
The joint convergence is derived by characteristic-function factorization,
including the empty product. This supports actual finite clock/mark rows. -/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_product_distribution {ι : Type*} [Fintype ι]
    (μ : ℕ → ι → ProbabilityMeasure ℝ) (ν : ι → ProbabilityMeasure ℝ)
    (h : ∀ i,Tendsto (fun n => μ n i) atTop
      (𝓝 (ν i))) :
    TendstoInDistribution (fun _ (x : ι → ℝ) => x) atTop id
      (fun n => Measure.pi (fun i => (μ n i : Measure ℝ))) (Measure.pi (fun i => (ν i : Measure ℝ))) := by
  have heuc : TendstoInDistribution (fun _ (x : ι → ℝ) => toLp 2 x) atTop (toLp 2)
      (fun n => Measure.pi (fun i => (μ n i : Measure ℝ))) (Measure.pi (fun i => (ν i : Measure ℝ))) := by
    apply TendstoInDistribution.of_tendsto_charFun
    · intro n
      exact (by fun_prop : Measurable (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).aemeasurable
    · exact (by fun_prop : Measurable (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).aemeasurable
    · intro θ
      have hsource (n : ℕ) := (iIndepFun_iff_charFun_pi
        (fun i => (measurable_pi_apply i).aemeasurable)).mp
          (iIndepFun_pi (μ := fun i => (μ n i : Measure ℝ)) (fun _ => measurable_id.aemeasurable)) θ
      have htarget := (iIndepFun_iff_charFun_pi
        (fun i => (measurable_pi_apply i).aemeasurable)).mp
          (iIndepFun_pi (μ := fun i => (ν i : Measure ℝ)) (fun _ => measurable_id.aemeasurable)) θ
      simp only [(measurePreserving_eval (fun i => (μ _ i : Measure ℝ)) _).map_eq] at hsource
      simp only [(measurePreserving_eval (fun i => (ν i : Measure ℝ)) _).map_eq] at htarget
      simp_rw [hsource,htarget]
      exact tendsto_finsetProd _ (fun i _ => ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h i) (θ i))
  exact heuc.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))

end ProSto.Basics
