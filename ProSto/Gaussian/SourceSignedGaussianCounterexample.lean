import ProSto.Gaussian.RademacherSourceRemarks
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-! The pair (Z, ε Z) from `ch-gaussiennes.tex`, lines 186–194. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Gaussian

private theorem fair_sign_gaussian_map {F : Type*} [MeasurableSpace F]
    (g : ℝ × ℝ → F) (hg : Measurable g) :
    ((rademacherSourceLaw 1).prod (gaussianReal 0 1)).map g =
      (1/2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun z => g (-1,z)) +
      (1/2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun z => g (1,z)) := by
  rw [rademacherSourceLaw, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ hg, Measure.map_smul,
    Measure.map_smul, Measure.map_map hg (by fun_prop), Measure.map_map hg (by fun_prop)]
  · rfl
  all_goals exact hg.aemeasurable

/-- A half atom at the origin excludes every Gaussian law, including a point mass. -/
private theorem half_atom_not_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (half : P.map U {0} = (1/2 : ℝ≥0∞)) : ¬ HasGaussianLaw U P := by
  intro hg
  rw [hg.map_eq_gaussianReal] at half
  by_cases hv : (Var[U; P]).toNNReal = 0
  · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton _)] at half
    by_cases hm : (∫ ω, U ω ∂P) = 0 <;> simp [hm, Set.indicator] at half <;>
      have hr := congrArg ENNReal.toReal half <;> norm_num at hr
  · let _ := nullSingletonClass_gaussianReal (μ := ∫ ω, U ω ∂P) hv
    simp at half
    have hr := congrArg ENNReal.toReal half
    norm_num at hr

/-- Independent standard normal and fair sign inputs give two standard normal
uncorrelated coordinates whose sum has a half atom at zero. The coordinates
are neither jointly Gaussian nor independent. -/
theorem signed_gaussian_pair_counterexample
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z ε : Ω → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hε : HasLaw ε (rademacherSourceLaw 1) P) (hind : IndepFun ε Z P) :
    let Y := fun ω => ε ω * Z ω
    HasLaw Y (gaussianReal 0 1) P ∧ covariance Z Y P = 0 ∧
      P {ω | Z ω + Y ω = 0} = 1/2 ∧
      ¬ HasGaussianLaw (fun ω => (Z ω, Y ω)) P ∧ ¬ IndepFun Z Y P := by
  let Y := fun ω => ε ω * Z ω
  let U := fun ω => Z ω + Y ω
  have hInput := hind.hasLaw_prod hε hZ
  have hYm : AEMeasurable Y P := hε.aemeasurable.mul hZ.aemeasurable
  have hUm : AEMeasurable U P := hZ.aemeasurable.add hYm
  have hY : HasLaw Y (gaussianReal 0 1) P := by
    refine ⟨hYm, ?_⟩
    let g := fun p : ℝ × ℝ => p.1 * p.2
    have hg : Measurable g := by fun_prop
    change P.map (g ∘ (fun ω => (ε ω, Z ω))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hInput.aemeasurable,
      hInput.map_eq, fair_sign_gaussian_map g hg]
    simp only [g, neg_one_mul, one_mul, gaussianReal_map_neg, neg_zero]
    rw [show (fun z : ℝ => z) = id from rfl, Measure.map_id]
    change (1/2 : ℝ≥0∞) • gaussianReal 0 1 + (1/2 : ℝ≥0∞) • gaussianReal 0 1 = gaussianReal 0 1
    rw [← add_smul]
    norm_num [ENNReal.inv_two_add_inv_two]
  have hAtom : P.map U {0} = (1/2 : ℝ≥0∞) := by
    let g := fun p : ℝ × ℝ => p.2 + p.1 * p.2
    have hg : Measurable g := by fun_prop
    change P.map (g ∘ (fun ω => (ε ω, Z ω))) {0} = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hInput.aemeasurable,
      hInput.map_eq, fair_sign_gaussian_map g hg]
    simp only [g, neg_one_mul, add_neg_cancel, one_mul, Measure.add_apply, Measure.smul_apply,
      smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hz : (fun z : ℝ => z + z) ⁻¹' ({0} : Set ℝ) = {0} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    let _ := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp [hz]
  have hCov : covariance Z Y P = 0 := by
    rw [covariance_eq_sub hZ.hasGaussianLaw.memLp_two hY.hasGaussianLaw.memLp_two]
    have hmean := hZ.integral_eq.trans integral_id_gaussianReal
    rw [hmean, zero_mul, sub_zero]
    have hind₂ := hind.comp measurable_id (show Measurable (fun z : ℝ => z^2) by fun_prop)
    change IndepFun ε (fun ω => (Z ω)^2) P at hind₂
    change (∫ ω, Z ω * Y ω ∂P) = 0
    rw [show (fun ω => Z ω * Y ω) = (fun ω => ε ω * (Z ω)^2) by funext ω; dsimp [Y]; ring,
      hind₂.integral_fun_mul_eq_mul_integral hε.aemeasurable.aestronglyMeasurable
        (hZ.aemeasurable.pow_const 2).aestronglyMeasurable, hε.integral_eq,
      rademacherSourceLaw_mean, zero_mul]
  have hPair : ¬ HasGaussianLaw (fun ω => (Z ω, Y ω)) P := by
    intro h
    exact half_atom_not_gaussian hAtom (h.map_fun (ContinuousLinearMap.fst ℝ ℝ ℝ +
      ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact ⟨hY, hCov, (Measure.map_apply_of_aemeasurable hUm (measurableSet_singleton _)).symm.trans hAtom,
    hPair, fun hi => hPair (hi.hasGaussianLaw hZ.hasGaussianLaw hY.hasGaussianLaw)⟩

/-- The two coordinate projections of the explicit product space supply the
independent inputs for the counterexample. -/
theorem signed_gaussian_counterexample_product_inputs :
    let P := (rademacherSourceLaw 1).prod (gaussianReal 0 1)
    HasLaw Prod.snd (gaussianReal 0 1) P ∧ HasLaw Prod.fst (rademacherSourceLaw 1) P ∧
      IndepFun Prod.fst Prod.snd P :=
  ⟨measurePreserving_snd.hasLaw, measurePreserving_fst.hasLaw,
    indepFun_prod measurable_id measurable_id⟩

end ProSto.Gaussian
