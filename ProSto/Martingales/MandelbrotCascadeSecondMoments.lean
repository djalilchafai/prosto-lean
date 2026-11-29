import ProSto.Martingales.MandelbrotCascadeSubtreeLaws
import ProSto.Martingales.MandelbrotCascadeFiltration
import Mathlib.Probability.Moments.Variance
import ProSto.Martingales.L2BoundedSourceConvergence

/-! Actual second moments for the Mandelbrot cascade, exam2025:208–211,489–505.
Primitive L2 inputs are intermediate interfaces. The final source endpoint
derives them from the actual extended nonnegative second-moment bound, then
proves the recurrence, uniform bound, AE/L2/L1 convergence and limit mean. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeVertexEnergy_sq_identity {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) (ω : Ω) :
    (mandelbrotCascadeVertexEnergy W root a ω)^2 = root^2/(2:ℝ)^k *
      mandelbrotCascadeVertexEnergy (fun v ω => (W v ω)^2) 1 a ω := by
  unfold mandelbrotCascadeVertexEnergy
  rw [Finset.prod_pow]
  field_simp

theorem mandelbrotCascadeVertexEnergy_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hL2 : ∀ v, MemLp (W v) 2 P) (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) :
    MemLp (mandelbrotCascadeVertexEnergy W root a) 2 P := by
  have hs : iIndepFun (fun v ω => (W v ω)^2) P :=
    hi.comp (fun _ (x : ℝ) => x^2) (fun _ => by fun_prop)
  have he := mandelbrotCascadeVertexEnergy_integrable P (fun v ω => (W v ω)^2)
    (fun v => (hm v).pow_const 2) hs (fun v => (hL2 v).integrable_sq) 1 a
  apply (memLp_two_iff_integrable_sq (show AEStronglyMeasurable
    (mandelbrotCascadeVertexEnergy W root a) P by
      apply Measurable.aestronglyMeasurable
      unfold mandelbrotCascadeVertexEnergy
      fun_prop)).mpr
  exact (he.const_mul (root^2/(2:ℝ)^k)).congr
    (Filter.Eventually.of_forall (fun ω => (mandelbrotCascadeVertexEnergy_sq_identity W root a ω).symm))

theorem mandelbrotCascadeTotalEnergy_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (hL2 : ∀ v, MemLp (W v) 2 P) (root : ℝ) (k : ℕ) :
    MemLp (mandelbrotCascadeTotalEnergy W root k) 2 P := by
  unfold mandelbrotCascadeTotalEnergy
  exact memLp_finsetSum _ (fun a _ => mandelbrotCascadeVertexEnergy_memLp_two P W hm hi hL2 root a)

theorem mandelbrotCascade_independent_pair_square_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G A B : Ω → ℝ) (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hFG : IndepFun F G P) (hAB : IndepFun A B P)
    (hp : IndepFun (fun ω => (A ω,B ω)) (fun ω => (F ω,G ω)) P) :
    (∫ ω, (F ω*A ω+G ω*B ω)^2 ∂P) =
      (∫ ω, (F ω)^2 ∂P)*(∫ ω, (A ω)^2 ∂P) +
      2*((∫ ω,F ω ∂P)*(∫ ω,G ω ∂P))*((∫ ω,A ω ∂P)*(∫ ω,B ω ∂P)) +
      (∫ ω, (G ω)^2 ∂P)*(∫ ω, (B ω)^2 ∂P) := by
  have hFA := hp.symm.comp measurable_fst measurable_fst
  have hGB := hp.symm.comp measurable_snd measurable_snd
  have hsq (U V : Ω → ℝ) (hU : MemLp U 2 P) (hV : MemLp V 2 P)
      (hi : IndepFun U V P) :
      Integrable (fun ω => (U ω*V ω)^2) P ∧
      (∫ ω, (U ω*V ω)^2 ∂P) = (∫ ω,(U ω)^2 ∂P)*(∫ ω,(V ω)^2 ∂P) := by
    have hh := hi.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
      (show Measurable (fun x : ℝ => x^2) by fun_prop)
    have he : (fun ω => (U ω*V ω)^2) =
        (fun ω => (U ω)^2) * (fun ω => (V ω)^2) := by funext ω; simp [mul_pow]
    rw [he]
    exact ⟨hh.integrable_mul hU.integrable_sq hV.integrable_sq,
      hh.integral_mul_eq_mul_integral hU.integrable_sq.aestronglyMeasurable
        hV.integrable_sq.aestronglyMeasurable⟩
  have h1 := hsq F A hF hA hFA
  have h2 := hsq G B hG hB hGB
  have hprod := hp.symm.comp (show Measurable (fun z : ℝ×ℝ => z.1*z.2) by fun_prop)
    (show Measurable (fun z : ℝ×ℝ => z.1*z.2) by fun_prop)
  have hFGi : Integrable (F*G) P := hF.integrable_mul hG
  have hABi : Integrable (A*B) P := hA.integrable_mul hB
  have hpi : Integrable (fun ω => (F ω*G ω)*(A ω*B ω)) P :=
    hprod.integrable_mul hFGi hABi
  have hpe : (∫ ω, (F ω*G ω)*(A ω*B ω) ∂P) =
      ((∫ ω,F ω ∂P)*(∫ ω,G ω ∂P))*((∫ ω,A ω ∂P)*(∫ ω,B ω ∂P)) := by
    have hh := hprod.integral_mul_eq_mul_integral hFGi.aestronglyMeasurable hABi.aestronglyMeasurable
    simp only [Pi.mul_apply,Function.comp_apply] at hh
    rw [hh]
    have hh1 := hFG.integral_mul_eq_mul_integral hF.aestronglyMeasurable hG.aestronglyMeasurable
    have hh2 := hAB.integral_mul_eq_mul_integral hA.aestronglyMeasurable hB.aestronglyMeasurable
    simpa only [Pi.mul_apply] using congrArg₂ (fun x y : ℝ => x*y) hh1 hh2
  calc
    _ = ∫ ω, (F ω*A ω)^2 + 2*((F ω*G ω)*(A ω*B ω)) + (G ω*B ω)^2 ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = (∫ ω,(F ω*A ω)^2 ∂P) + 2*(∫ ω,(F ω*G ω)*(A ω*B ω) ∂P) +
        (∫ ω,(G ω*B ω)^2 ∂P) := by
      rw [integral_add (f := fun ω => (F ω*A ω)^2+2*((F ω*G ω)*(A ω*B ω)))
        (g := fun ω => (G ω*B ω)^2) (h1.1.add (hpi.const_mul 2)) h2.1,
        integral_add (f := fun ω => (F ω*A ω)^2) (g := fun ω => 2*((F ω*G ω)*(A ω*B ω)))
          h1.1 (hpi.const_mul 2),integral_const_mul]
    _ = _ := by rw [h1.2,h2.2,hpe]; ring

theorem mandelbrotCascadeTotalEnergy_second_moment_recurrence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hL2 : ∀ v, MemLp (W v) 2 P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) (k : ℕ) :
    (∫ ω, (mandelbrotCascadeTotalEnergy W root (k+1) ω)^2 ∂P) =
      (∫ ω, (W [false] ω)^2 ∂P)/2 *
        (∫ ω, (mandelbrotCascadeTotalEnergy W root k ω)^2 ∂P) + root^2/2 := by
  obtain ⟨A,B,hs,hA,hB,hAB,hp⟩ := mandelbrotCascadeSubtree_source P W hm hi
    (fun v w _ _ => heq v w) root k
  have ht := mandelbrotCascadeTotalEnergy_memLp_two P W hm hi hL2 root k
  have hA2 : MemLp A 2 P := hA.memLp_iff.mpr ht
  have hB2 : MemLp B 2 P := hB.memLp_iff.mpr ht
  have hFG : IndepFun (W [false]) (W [true]) P := hi.indepFun (by decide)
  have hsq := mandelbrotCascade_independent_pair_square_integral P (W [false]) (W [true]) A B
    (hL2 _) (hL2 _) hA2 hB2 hFG hAB hp
  have hI (v : List Bool) : Integrable (W v) P := (hL2 v).integrable (by norm_num)
  have heM := (mandelbrotCascadeTotalEnergy_expectation P W hm hi hI hmean root k).2
  have hAm : (∫ ω,A ω ∂P) = root := hA.integral_eq.trans heM
  have hBm : (∫ ω,B ω ∂P) = root := hB.integral_eq.trans heM
  have hAs : (∫ ω,(A ω)^2 ∂P) = ∫ ω,(mandelbrotCascadeTotalEnergy W root k ω)^2 ∂P :=
    (hA.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq
  have hBs : (∫ ω,(B ω)^2 ∂P) = ∫ ω,(mandelbrotCascadeTotalEnergy W root k ω)^2 ∂P :=
    (hB.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq
  have hGs : (∫ ω,(W [true] ω)^2 ∂P) = ∫ ω,(W [false] ω)^2 ∂P :=
    ((heq [true] [false]).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq
  have he (ω : Ω) : (mandelbrotCascadeTotalEnergy W root (k+1) ω)^2 =
      (1/4:ℝ)*(W [false] ω*A ω+W [true] ω*B ω)^2 := by
    rw [hs ω]
    ring
  calc
    _ = ∫ ω,(1/4:ℝ)*(W [false] ω*A ω+W [true] ω*B ω)^2 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = (1/4:ℝ)*(∫ ω,(W [false] ω*A ω+W [true] ω*B ω)^2 ∂P) := integral_const_mul _ _
    _ = _ := by rw [hsq,hmean,hmean,hAm,hBm,hAs,hBs,hGs]; ring

theorem mandelbrotCascadeTotalEnergy_uniform_second_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hL2 : ∀ v, MemLp (W v) 2 P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hm2 : (∫ ω,(W [false] ω)^2 ∂P) < 2) (root : ℝ) :
    ∃ C : ℝ, ∀ k, (∫ ω,(mandelbrotCascadeTotalEnergy W root k ω)^2 ∂P) ≤ C := by
  let m2 := ∫ ω,(W [false] ω)^2 ∂P
  let C := max (root^2) (root^2/(2-m2))
  have hden : 0 < 2-m2 := by dsimp [m2]; linarith
  have hq : 0 ≤ m2/2 := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)
  have hC : m2/2*C+root^2/2 ≤ C := by
    have hh : root^2 ≤ C*(2-m2) := (div_le_iff₀ hden).mp (le_max_right _ _)
    nlinarith
  refine ⟨C,?_⟩
  intro k
  induction k with
  | zero =>
    have he (ω : Ω) : mandelbrotCascadeTotalEnergy W root 0 ω = root := by
      simp [mandelbrotCascadeTotalEnergy,mandelbrotCascadeVertexEnergy]
    simp_rw [he]
    simpa only [integral_const,probReal_univ,one_smul] using
      (show root^2 ≤ C from le_max_left _ _)
  | succ k hk =>
    rw [mandelbrotCascadeTotalEnergy_second_moment_recurrence P W hm hi heq hL2 hmean]
    nlinarith [mul_le_mul_of_nonneg_left hk hq]

/-- A finite extended second moment, not Lean's zero value for an undefined
Bochner integral, is the source condition on the nonnegative square. -/
theorem mandelbrotCascade_weights_L2_from_second_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v))
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) :
    (∀ v, MemLp (W v) 2 P) ∧ (∫ ω,(W [false] ω)^2 ∂P) < 2 := by
  have h0 : MemLp (W [false]) 2 P := by
    apply (memLp_two_iff_integrable_sq (hm [false]).aestronglyMeasurable).mpr
    refine ⟨((hm [false]).pow_const 2).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg (W [false] ω))).mpr
    exact hsecond.trans (by norm_num)
  refine ⟨fun v => (heq v [false]).memLp_iff.mpr h0,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal h0.integrable_sq
    (Filter.Eventually.of_forall fun ω => sq_nonneg (W [false] ω))
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mp
  rw [he]
  simpa using hsecond

/-- Original finite-second-moment cascade convergence, including equality of
mean of the limit to the deterministic root. All bounds come from the weights. -/
theorem mandelbrotCascadeTotalEnergy_L2_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun k => mandelbrotCascadeTotalEnergy W root k ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k - L) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k - L) 1 P) atTop (𝓝 0) ∧
      (∫ ω,L ω ∂P) = root := by
  obtain ⟨hL2,hm2⟩ := mandelbrotCascade_weights_L2_from_second_moment_bound P W hm heq hsecond
  have hI (v : List Bool) : Integrable (W v) P := (hL2 v).integrable (by norm_num)
  have hmart := mandelbrotCascadeTotalEnergy_martingale P W hm hi hI hmean root
  have hb := mandelbrotCascadeTotalEnergy_uniform_second_moments P W hm hi heq hL2 hmean hm2 root
  have hcoords := mandelbrotCascadeTotalEnergy_memLp_two P W hm hi hL2 root
  have hbound := (secondMomentSup_lt_top_iff_uniformBound _ hcoords).mpr hb
  obtain ⟨L,hL,hAE,h2,h1,hlimMean,_⟩ := l2Bounded_martingale_source_convergence
    (mandelbrotCascadeFiltration W hm) (mandelbrotCascadeTotalEnergy W root) hmart hbound
  refine ⟨L,hL,hAE,h2,h1,?_⟩
  exact hlimMean.symm.trans (mandelbrotCascadeTotalEnergy_expectation P W hm hi hI hmean root 0).2

end ProSto.Martingales
