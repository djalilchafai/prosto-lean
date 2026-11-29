import ProSto.Markov.SourceGibbsRandomScanRow
import Mathlib.Probability.Kernel.CondDistrib

/-! Sampling the coordinate index and then its conditional replacement. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {F Ω : Type*} [Countable F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace Ω] {d : ℕ}

theorem gibbs_two_stage_sampler (μ : Measure (Fin d → F)) [IsProbabilityMeasure μ]
    (positive : ∀ x, 0 < μ {x}) (index : Measure (Fin d)) [IsProbabilityMeasure index]
    (x : Fin d → F) :
    let κ := Kernel.ofFunOfCountable (fun i => gibbsConditionalCoordinate μ i x)
    let actual := gibbsRandomScanRow μ (fun i => index {i}) x
    let update := fun w : Fin d × F => Function.update x w.1 w.2
    IsProbabilityMeasure (index ⊗ₘ κ) ∧
      ((index ⊗ₘ κ).map Prod.fst = index) ∧
      ((index ⊗ₘ κ).map update = actual) ∧
      (∀ i t j, update (i,t) j = if j=i then t else x j) ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (I : Ω → Fin d) (T : Ω → F),
        Measurable I → Measurable T → P.map I = index → condDistrib T I P =ᵐ[P.map I] κ →
          P.map (fun ω => Function.update x (I ω) (T ω)) = actual := by
  classical
  intro κ actual update
  letI : IsMarkovKernel κ := ⟨fun i => (gibbs_original_conditional_coordinate μ positive μ id measurable_id
    (by simp) i x).2.2.1⟩
  have mup : Measurable update := measurable_of_countable _
  have full : (index ⊗ₘ κ).map update = actual := by
    ext B mb
    rw [Measure.map_apply mup mb,Measure.compProd_apply (mup mb),lintegral_countable']
    change _ = (Measure.sum _) B
    rw [Measure.sum_apply _ mb]
    apply tsum_congr; intro i
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable (Function.update x i)) mb,mul_comm]
    rfl
  refine ⟨inferInstance,?_,full,?_,?_⟩
  · exact Measure.fst_compProd index κ
  · intro i t j
    by_cases h : j=i <;> simp [update,h,Function.update_of_ne]
  · intro P _ I T mi mt hi hcond
    have joint : P.map (fun ω => (I ω,T ω)) = index ⊗ₘ κ := by
      rw [←compProd_map_condDistrib mi.aemeasurable mt.aemeasurable,←hi]
      exact Measure.compProd_congr hcond
    calc
      _ = (P.map (fun ω => (I ω,T ω))).map update := (Measure.map_map mup (mi.prodMk mt)).symm
      _ = actual := by rw [joint,full]
end ProSto.Markov
