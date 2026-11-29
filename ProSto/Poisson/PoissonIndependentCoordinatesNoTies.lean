import ProSto.Poisson.PoissonUniformSortingMap
import Mathlib.Probability.Independence.Basic

/-! Null coordinate ties follow from actual product independence and
atomlessness, by Fubini on the diagonal. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

theorem poisson_product_coordinates_no_ties (n : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ w : Fin n → ℝ ∂Measure.pi (fun _ => ν), Function.Injective w := by
  have hind : iIndepFun (fun i : Fin n => fun w : Fin n → ℝ => w i)
      (Measure.pi (fun _ : Fin n => ν)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hp : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} := by
    simpa only [Set.compl_ofPred] using
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae hp).mpr
    exact Filter.Eventually.of_forall fun x => by
      rw [ae_iff]
      simp
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  have hmap : (Measure.pi (fun _ : Fin n => ν)).map (fun w => (w i, w j)) = ν.prod ν := by
    rw [(hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
      (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq]
  have hn : ∀ᵐ w : Fin n → ℝ ∂Measure.pi (fun _ => ν), w i ≠ w j := by
    rw [← hmap] at hdiag
    exact (ae_map_iff ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      hp).mp hdiag
  exact hn.mono fun _ h hEq => (h hEq).elim

end ProSto.Poisson
