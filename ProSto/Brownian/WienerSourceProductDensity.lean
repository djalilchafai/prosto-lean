import ProSto.Brownian.WienerSourcePathSpace
import ProSto.Gaussian.MaxwellIsotropicGaussianDensity

/-! Finite-product density and measure-preserving transport identities used
for the literal Brownian heat-kernel cylinders. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceWiener_lintegral_finite_product
    {V : Type*} [MeasurableSpace V] (n : ℕ) (μ : Fin n → Measure V)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → V → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → V, ∏ i, f i (x i) ∂Measure.pi μ)=∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit := measurePreserving_piFinSuccAbove μ 0
    rw [← hsplit.symm.lintegral_comp (by fun_prop)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
      Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hleft : AEMeasurable (f 0) (μ 0) := (hf 0).aemeasurable
    have hright : AEMeasurable (fun x : Fin n → V => ∏ i, f i.succ (x i)) (Measure.pi (fun i => μ i.succ)) :=
      (Finset.measurable_prod Finset.univ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable
    rw [lintegral_prod_mul hleft hright]
    rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

theorem sourceWiener_finite_product_density
    {V : Type*} [MeasurableSpace V] (n : ℕ) (μ ν : Fin n → Measure V)
    [∀ i, SigmaFinite (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin n → V → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (hν : ∀ i, ν i=(μ i).withDensity (f i)) :
    Measure.pi ν=(Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  classical
  apply Measure.pi_eq
  intro D hD
  rw [withDensity_apply _ (MeasurableSet.univ_pi hD), ← lintegral_indicator (MeasurableSet.univ_pi hD)]
  have he : (Set.univ.pi D).indicator (fun x => ∏ i, f i (x i)) =
      (fun x => ∏ i, (D i).indicator (f i) (x i)) := by
    funext x
    by_cases hx : x∈Set.univ.pi D
    · have hx' : ∀ i, x i∈D i := by simpa using hx
      simp [hx']
    · have hx' : ∃ i, x i∉D i := by simpa [Set.mem_pi] using hx
      obtain ⟨i,hi⟩ := hx'
      have hp : (∏ i, (D i).indicator (f i) (x i))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hx,hp]
  rw [he, sourceWiener_lintegral_finite_product n μ _ (fun i => (hf i).indicator (hD i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hD i),hν i,withDensity_apply _ (hD i)]

theorem sourceWiener_map_density_equiv
    {V W : Type*} [MeasurableSpace V] [MeasurableSpace W] (e : V ≃ᵐ W)
    (μ : Measure V) (ν : Measure W) (he : MeasurePreserving e μ ν)
    (f : V → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e=ν.withDensity (fun y => f (e.symm y)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ (hS.preimage e.measurable),withDensity_apply _ hS]
  simpa using he.setLIntegral_comp_preimage hS (hf.comp e.symm.measurable)

end ProSto.Brownian
