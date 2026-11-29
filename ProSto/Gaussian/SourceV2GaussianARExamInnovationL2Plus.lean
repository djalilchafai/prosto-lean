import ProSto.Gaussian.SourceGaussianARExamSquareUIRepair
import ProSto.Basics.SourceUniformIntegrabilityExamples
import ProSto.Basics.SourceTightnessUIAnalogies

/-!
# Midterm 2025–2026, AR(1) exercise: the `L^{2+δ}` bound of the innovations (corrected source v2)

Source: `partiel-prosto-2025-2026.tex`, v2 lines 352–361 (corrected source v2):
"…et comme elle est bornée dans $L^{2+\varepsilon}$, son carré est u.i.\ et convergerait
alors dans $L^2$…".

The v2 text replaces the false step "bounded in `L²` ⇒ u.i. ⇒ `L²` convergence" (refuted by
`ProSto.Gaussian.gaussian_ar_exam_square_UI_counterexample`) by "bounded in `L^{2+δ}` ⇒ the
square is u.i.". The source reuses the letter `ε` for the exponent; here it is a separate `δ > 0`.

* `gaussian_ar_exam_innovation_bounded_L2plus`: the `N(0,1)` innovations are bounded in
  `L^{2+δ}` for every `δ > 0` (only identical Gaussian laws are used, no independence).
* `gaussian_ar_exam_innovation_sq_UI_of_L2plus`: the printed route, on the original objects:
  from that bound, `source_ui_of_bounded_Lp` applied to `ε_n²` with `p = 1 + δ/2` gives the
  course definition of u.i. for the squares, and the bridges give Mathlib's
  `UniformIntegrable (fun n ω => ε n ω ^ 2) 1 P`.
* `gaussian_ar_exam_recursion_L2plus_route`: the same for the shifted innovations
  `ε_{n+1} = X_{n+1} - θ X_n` of the recursion, packaged with the remaining conclusions of
  `gaussian_ar_exam_square_UI_recursion_proof` (convergence in probability ⇒ `L²` convergence,
  `L²` separation, no limit in probability).
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

/-- **v2 l. 354–355 (premise).** The `N(0,1)` innovations are bounded in `L^{2+δ}`, `δ > 0`. -/
theorem gaussian_ar_exam_innovation_bounded_L2plus
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, ∫⁻ ω, ‖ε n ω‖ₑ ^ (2+δ) ∂P ≤ C := by
  refine ⟨∫⁻ x, ‖x‖ₑ ^ (2+δ) ∂(gaussianReal 0 1), ?_, fun n => le_of_eq ?_⟩
  · have h := memLp_id_gaussianReal (μ := 0) (v := 1) (2+δ).toNNReal
    have hp : ((2+δ).toNNReal : ℝ≥0∞) ≠ 0 := by simp; linarith
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp ENNReal.coe_ne_top h.eLpNorm_lt_top
    simpa [Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 2+δ)] using this
  · exact (hl n).lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ (2+δ))
      (by fun_prop)

/-- **v2 l. 354–356 (printed route).** Bounded in `L^{2+δ}` ⇒ the squares are u.i., obtained
through the course lemma `source_ui_of_bounded_Lp` (exponent `1 + δ/2` on `ε_n²`) and the
bridges to `IsUniformlyIntegrable` and Mathlib's `UniformIntegrable`. -/
theorem gaussian_ar_exam_innovation_sq_UI_of_L2plus
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k))
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, ∫⁻ ω, ‖ε n ω‖ₑ ^ (2+δ) ∂P ≤ C) ∧
      ProSto.Basics.SourceUIDefinition P (fun n ω => ε n ω ^ 2) ∧
      ProSto.Basics.IsUniformlyIntegrable P (fun n ω => ‖ε n ω ^ 2‖₊) ∧
      UniformIntegrable (fun n ω => ε n ω ^ 2) 1 P := by
  have hb := gaussian_ar_exam_innovation_bounded_L2plus P ε hl hδ
  have hmsq : ∀ n, Measurable (fun ω => ε n ω ^ 2) := fun n => (hm n).pow_const 2
  have hsrc : ProSto.Basics.SourceUIDefinition P (fun n ω => ε n ω ^ 2) := by
    refine ProSto.Basics.source_ui_of_bounded_Lp P _ hmsq (p := 1 + δ/2) (by linarith) ?_
    obtain ⟨C, hC, hbd⟩ := hb
    refine ⟨C, hC, fun n => le_trans (le_of_eq ?_) (hbd n)⟩
    refine lintegral_congr fun ω => ?_
    rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; push_cast; ring
  have hui := (ProSto.Basics.sourceUIDefinition_iff_isUniformlyIntegrable P _).1 hsrc
  exact ⟨hb, hsrc, hui, (ProSto.Basics.source_ui_iff_uniformIntegrable_one P _ hmsq).1 hui⟩

/-- **v2 l. 352–361, whole argument on the recursion, with the `L^{2+δ}` route.** For the
shifted innovations `e_n = ε_{n+1}` of `X = gaussianARFromInnovations θ ε`: bounded in
`L^{2+δ}`, squares u.i. (course definition and Mathlib's), convergence in probability of `X`
would force `e → (1-θ)X_∞` in probability and in `L²`, the `L²` separation
`‖e_n - e_m‖² = 2 = 2σ²`, and hence no limit in probability. -/
theorem gaussian_ar_exam_recursion_L2plus_route
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k))
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ) :
    let X := gaussianARFromInnovations θ ε
    let e := fun k => ε (k+1)
    let U := fun n => (show MemLp (e n) 2 P from (hl (n+1)).memLp (memLp_id_gaussianReal 2)).toLp (e n)
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, ∫⁻ ω, ‖e n ω‖ₑ ^ (2+δ) ∂P ≤ C) ∧
      ProSto.Basics.SourceUIDefinition P (fun n ω => e n ω ^ 2) ∧
      UniformIntegrable (fun n ω => e n ω ^ 2) 1 P ∧
      (∀ Z, TendstoInMeasure P X atTop Z →
        TendstoInMeasure P e atTop (fun ω => (1-θ)*Z ω) ∧
        Tendsto (fun n => eLpNorm (e n - fun ω => (1-θ)*Z ω) 2 P) atTop (𝓝 0)) ∧
      (∀ n m, n≠m → ‖U n - U m‖^2=2) ∧ ¬ ∃ Z, TendstoInMeasure P X atTop Z := by
  intro X e U
  obtain ⟨hb, hsrc, -, hui⟩ :=
    gaussian_ar_exam_innovation_sq_UI_of_L2plus P e (fun n => hm (n+1)) (fun n => hl (n+1)) hδ
  obtain ⟨-, h2, h3, h4⟩ := gaussian_ar_exam_square_UI_recursion_proof P θ ε hm hi hl
  exact ⟨hb, hsrc, hui, h2, h3, h4⟩

end ProSto.Gaussian
