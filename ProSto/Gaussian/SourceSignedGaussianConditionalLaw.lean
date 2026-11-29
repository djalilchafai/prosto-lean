import ProSto.Gaussian.SourceSignedGaussianCounterexample
import Mathlib.Probability.Kernel.CondDistrib

/-! The conditional law of the coordinates in the signed Gaussian example. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section
namespace ProSto.Gaussian

/-- The explicit conditional kernel assigns equal mass to the two signed values. -/
def signedGaussianConditionalKernel : Kernel ℝ ℝ where
  toFun := rademacherSourceLaw
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [rademacherSourceLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.mul ((Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp measurable_neg))).add
      (measurable_const.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac))

instance : IsMarkovKernel signedGaussianConditionalKernel :=
  ⟨fun x => rademacherSourceLaw_probability x⟩

/-- This version specifies a probability measure for every real conditioning value. -/
theorem signedGaussianConditionalKernel_apply (x : ℝ) :
    signedGaussianConditionalKernel x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-x) + (1 / 2 : ℝ≥0∞) • Measure.dirac x := rfl

private theorem signed_graph_mixture (μ : Measure ℝ) [SFinite μ] :
    μ ⊗ₘ signedGaussianConditionalKernel =
      (1 / 2 : ℝ≥0∞) • μ.map (fun x => (x, -x)) +
      (1 / 2 : ℝ≥0∞) • μ.map (fun x => (x, x)) := by
  let negK := Kernel.deterministic (fun x : ℝ => -x) measurable_neg
  let idK : Kernel ℝ ℝ := Kernel.deterministic (fun x : ℝ => x) measurable_id
  rw [← Measure.compProd_deterministic measurable_neg,
    ← Measure.compProd_deterministic (f := fun x : ℝ => x) measurable_id]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.compProd_apply hs, Measure.compProd_apply hs]
  have hm₁ := Kernel.measurable_kernel_prodMk_left (κ := negK) hs
  have hm₂ := Kernel.measurable_kernel_prodMk_left (κ := idK) hs
  change (∫⁻ x, (1 / 2 : ℝ≥0∞) * negK x (Prod.mk x ⁻¹' s) +
      (1 / 2 : ℝ≥0∞) * idK x (Prod.mk x ⁻¹' s) ∂μ) = _
  have hm : Measurable (fun x => (1 / 2 : ℝ≥0∞) * negK x (Prod.mk x ⁻¹' s)) :=
    measurable_const.mul hm₁
  rw [lintegral_add_left hm,
    lintegral_const_mul _ hm₁, lintegral_const_mul _ hm₂]
  rfl

private theorem map_independent_sign_input {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z ε : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hZ : HasLaw Z μ P) (hε : HasLaw ε (rademacherSourceLaw 1) P) (hind : IndepFun ε Z P)
    (g : ℝ × ℝ → F) (hg : Measurable g) :
    P.map (fun ω => g (ε ω, Z ω)) =
      (1 / 2 : ℝ≥0∞) • μ.map (fun z => g (-1, z)) +
      (1 / 2 : ℝ≥0∞) • μ.map (fun z => g (1, z)) := by
  have hInput := hind.hasLaw_prod hε hZ
  change P.map (g ∘ (fun ω => (ε ω, Z ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hInput.aemeasurable,
    hInput.map_eq, rademacherSourceLaw, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ hg,
    Measure.map_smul, Measure.map_smul, Measure.map_map hg (by fun_prop),
    Measure.map_map hg (by fun_prop)]
  · rfl
  all_goals exact hg.aemeasurable

/-- For the actual pair (Z, εZ), conditioning either coordinate on the other gives
the explicit symmetric two-point law, almost everywhere for the conditioning law.
The first direction is the identity printed at line 195. -/
theorem signed_gaussian_conditional_laws
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z ε : Ω → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hε : HasLaw ε (rademacherSourceLaw 1) P) (hind : IndepFun ε Z P) :
    let Y := fun ω => ε ω * Z ω
    (condDistrib Z Y P =ᵐ[P.map Y] rademacherSourceLaw) ∧
    (condDistrib Y Z P =ᵐ[P.map Z] rademacherSourceLaw) := by
  let Y := fun ω => ε ω * Z ω
  have hY := (signed_gaussian_pair_counterexample P Z ε hZ hε hind).1
  have hflip : (gaussianReal 0 1).map (fun z : ℝ => (-z, z)) =
      (gaussianReal 0 1).map (fun z : ℝ => (z, -z)) := by
    let g := fun z : ℝ => (z, -z)
    have hg : Measurable g := by fun_prop
    have heq := Measure.map_map (μ := gaussianReal 0 1) hg measurable_neg
    simpa [g, Function.comp_def, gaussianReal_map_neg] using heq.symm
  constructor
  · apply condDistrib_ae_eq_of_measure_eq_compProd (κ := signedGaussianConditionalKernel)
      hY.aemeasurable hZ.aemeasurable
    rw [hY.map_eq, signed_graph_mixture]
    simpa only [neg_one_mul, one_mul, hflip] using map_independent_sign_input hZ hε hind
      (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) (by fun_prop)
  · apply condDistrib_ae_eq_of_measure_eq_compProd (κ := signedGaussianConditionalKernel)
      hZ.aemeasurable hY.aemeasurable
    rw [hZ.map_eq, signed_graph_mixture]
    simpa only [neg_one_mul, one_mul] using map_independent_sign_input hZ hε hind
      (fun p : ℝ × ℝ => (p.2, p.1 * p.2)) (by fun_prop)

end ProSto.Gaussian
