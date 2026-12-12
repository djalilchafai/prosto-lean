import ProSto.Brownian.BmhitActualStoppedExponential
import ProSto.Brownian.BmdensInverseSquareLaw
import ProSto.Brownian.GaussianInverseSquareDensity
import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.BmFourierLaplaceMgfUniqueness

/-! Inversion of the positive-level Brownian hitting transform, French
lines 813–814. The candidate density is tested independently by Gaussian
change of variables; the nonnegative Laplace transform determines its law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The Gaussian change of variables u = x − k/x on the positive half-line.
The two reflected inverse-branch derivatives add to one. -/
private theorem inverseSquare_gaussian_integral (k : ℝ) (hk : 0 < k) :
    (∫ x, gaussianPDFReal 0 1 x * Real.exp (-(k^2)/(2*x^2))) = Real.exp (-k) := by
  let g := gaussianPDFReal 0 1
  let f := fun x : ℝ => g x * Real.exp (-(k^2)/(2*x^2))
  let s := fun u : ℝ => Real.sqrt (u^2+4*k)
  let H := fun u : ℝ => (u+s u)/2
  let D := fun u : ℝ => (1+u/s u)/2
  have hs (u : ℝ) : (s u)^2 = u^2+4*k := Real.sq_sqrt (by positivity)
  have hspos (u : ℝ) : 0 < s u := Real.sqrt_pos.mpr (by positivity)
  have habs (u : ℝ) : |u| < s u := by nlinarith [hs u, sq_abs u, hspos u, abs_nonneg u]
  have hH (u : ℝ) : 0 < H u := by dsimp [H]; linarith [habs u, neg_le_abs u]
  have hD (u : ℝ) : 0 ≤ D u ∧ D u ≤ 1 := by
    have hu := (le_abs_self u).trans (habs u).le
    have hv := (neg_le_abs u).trans (habs u).le
    have h1 : u/s u ≤ 1 := (div_le_one (hspos u)).2 hu
    have h2 : -1 ≤ u/s u := (le_div_iff₀ (hspos u)).2 (by linarith)
    dsimp [D]; constructor <;> linarith
  have hroot (u : ℝ) : H u ^ 2 - u * H u = k := by dsimp [H]; nlinarith [hs u]
  have hinv (u : ℝ) : H u - k / H u = u := by
    field_simp [(hH u).ne']; nlinarith [hroot u]
  have hinj : Function.Injective H := fun u v huv => by rw [← hinv u, huv, hinv]
  have himg : H '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u, _, rfl⟩; exact hH u
    · intro hx
      have hx' : 0 < x := hx
      let u := x - k/x
      have hq : x^2-u*x=k := by dsimp [u]; field_simp; ring
      refine ⟨u, trivial, ?_⟩
      have hsum : 0 < H u + x - u := by dsimp [u]; linarith [hH u, div_pos hk hx']
      have hprod : (H u-x)*(H u+x-u)=0 := by nlinarith [hroot u,hq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum.ne')
  have hder (u : ℝ) : HasDerivAt H (D u) u := by
    have h := (((hasDerivAt_id u).pow 2).add_const (4*k)).sqrt (by positivity : u^2+4*k ≠ 0)
    convert ((hasDerivAt_id u).add h).div_const 2 using 1
    · rfl
    · dsimp [D,s]; field_simp
  have hcalc (u : ℝ) : f (H u) = Real.exp (-k) * g u := by
    dsimp [f,g,gaussianPDFReal]
    simp only [mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (-k)), ← Real.exp_add]
    congr 2
    have hx := hH u
    have hir := congrArg (fun v : ℝ => v^2) (hinv u)
    field_simp [hx.ne'] at hir ⊢
    nlinarith
  have hj := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hder u).hasDerivWithinAt) hinj.injOn f
  rw [himg, setIntegral_univ] at hj
  simp only [abs_of_nonneg (hD _).1, smul_eq_mul, hcalc] at hj
  have he (u : ℝ) : g (-u) = g u := by simp [g,gaussianPDFReal]
  have hsneg (u : ℝ) : s (-u)=s u := by simp [s]
  have hDneg (u : ℝ) : D (-u) = 1-D u := by simp [D,hsneg]; ring
  let w := fun u : ℝ => D u * g u
  have hw : Integrable w := by
    apply (integrable_gaussianPDFReal 0 1).mono'
    · dsimp [w,D,s,g]; fun_prop
    · exact .of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD u).1 (gaussianPDFReal_nonneg _ _ _))]
        exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (hD u).2
  have hsym : (∫ u, w (-u)) = ∫ u, w u := integral_neg_eq_self w volume
  have hwinv : (fun u => w (-u)) = fun u => g u - w u := by
    funext u; simp only [w,he,hDneg]; ring
  rw [hwinv, integral_sub (integrable_gaussianPDFReal 0 1) hw,
    show ∫ u, g u = 1 from integral_gaussianPDFReal_eq_one _ one_ne_zero] at hsym
  have hj' : (∫ x in Ioi 0, f x) = Real.exp (-k) * ∫ u, w u := by
    rw [hj, ← integral_const_mul]; apply integral_congr_ae
    exact .of_forall fun u => by dsimp [w]; ring
  have habsf (u : ℝ) : f |u| = f u := by simp [f,g,gaussianPDFReal,sq_abs]
  change (∫ x, f x) = _
  rw [← show (fun x => f |x|) = f from funext habsf, integral_comp_abs]
  rw [hj']; nlinarith [congrArg (fun t : ℝ => Real.exp (-k)*t) hsym]

/-- The compact variable exp(-X) has all its moments given by the
integer values of the Laplace transform. Its exponential series converges
under the integral for every real parameter. -/
private theorem expNeg_mgf_series {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) (u : ℝ) :
    mgf (fun ω => Real.exp (-X ω)) P u =
      ∑' n : ℕ, (u^n / n.factorial) * ∫ ω, Real.exp (-(n : ℝ)*X ω) ∂P := by
  let g := fun (n : ℕ) ω => (u^n / n.factorial) * Real.exp (-(n : ℝ)*X ω)
  have hb (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ |u|^n/n.factorial := by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ n.factorial),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (hX ω)))
  have hi (n : ℕ) : Integrable (g n) P :=
    (integrable_const _).mono' (by dsimp [g]; fun_prop) (.of_forall (hb n))
  have hsum := (Real.summable_pow_div_factorial |u|).of_nonneg_of_le
    (fun n => integral_nonneg fun ω => norm_nonneg (g n ω))
    (fun n => by simpa using integral_mono (hi n).norm (integrable_const (|u|^n/n.factorial)) (hb n))
  have hex (ω : Ω) : ∑' n, g n ω = Real.exp (u * Real.exp (-X ω)) := by
    have e (v : ℝ) : Real.exp v = ∑' n : ℕ, v^n / n.factorial := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [e (u * Real.exp (-X ω))]
    apply tsum_congr
    intro n
    dsimp [g]
    rw [mul_pow, ← Real.exp_natCast_mul]
    rw [show (n:ℝ) * -X ω = -(n:ℝ)*X ω by ring]
    ring
  change (∫ ω, Real.exp (u*Real.exp (-X ω)) ∂P) = _
  rw [← show (fun ω => ∑' n, g n ω) = _ from funext hex, ← integral_tsum_of_summable_integral_norm hi hsum]
  exact tsum_congr fun n => integral_const_mul _ _

/-- Nonnegative observations on different probability spaces have the same
law when their one-sided Laplace transforms agree at the natural numbers. -/
theorem nonneg_law_eq_of_integer_laplace {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (hm : Measurable X) (hn : Measurable Y)
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ξ, 0 ≤ Y ξ)
    (h : ∀ n : ℕ, (∫ ω, Real.exp (-(n : ℝ)*X ω) ∂P) =
      ∫ ξ, Real.exp (-(n : ℝ)*Y ξ) ∂Q) : P.map X = Q.map Y := by
  let f := fun x : ℝ => Real.exp (-x)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi (u : ℝ) : Integrable (fun ω => Real.exp (u * f (X ω))) P := by
    apply (integrable_const (Real.exp |u|)).mono' (by dsimp [f]; fun_prop)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc u * f (X ω) ≤ |u| * f (X ω) := mul_le_mul_of_nonneg_right (le_abs_self u) (Real.exp_pos _).le
         _ ≤ |u| := mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hX ω)))
  have hfull : integrableExpSet (f ∘ X) P = univ := Set.eq_univ_iff_forall.mpr hi
  have he : mgf (f ∘ X) P = mgf id (Q.map (f ∘ Y)) := by
    funext u
    change _ = ∫ z, Real.exp (u*z) ∂(Q.map (f ∘ Y))
    rw [integral_map (hf.comp hn).aemeasurable (by fun_prop)]
    change mgf (fun ω => Real.exp (-X ω)) P u = mgf (fun ξ => Real.exp (-Y ξ)) Q u
    rw [expNeg_mgf_series P X hm hX, expNeg_mgf_series Q Y hn hY]
    simp_rw [h]
  let : IsProbabilityMeasure (Q.map (f ∘ Y)) := (Measure.isProbabilityMeasure_map_iff (hf.comp hn).aemeasurable).2 inferInstance
  have heq := source_law_eq_of_mgf P (f ∘ X) (hf.comp hm).aemeasurable (Q.map (f ∘ Y))
    (by rw [hfull]; simp) he
  have hg : Measurable (fun z : ℝ => -Real.log z) := Real.measurable_log.neg
  have hr := congrArg (Measure.map (fun z : ℝ => -Real.log z)) heq
  rwa [Measure.map_map hg (hf.comp hm), Measure.map_map hg (hf.comp hn),
    show (fun z : ℝ => -Real.log z) ∘ f ∘ X = X by funext ω; simp [f],
    show (fun z : ℝ => -Real.log z) ∘ f ∘ Y = Y by funext ξ; simp [f]] at hr

/-- Transform of the candidate computed from its Gaussian inverse-square
representation, without any information about Brownian hitting laws. -/
theorem levy_inverse_square_laplace (a : ℝ) (ha : 0 < a) (l : ℝ) (hl : 0 ≤ l) :
    (∫ x, Real.exp (-l * levyInverseSquare a x) ∂gaussianReal 0 1) =
      Real.exp (-a * Real.sqrt (2*l)) := by
  obtain rfl | hl := hl.eq_or_lt
  · simp
  let k := a * Real.sqrt (2*l)
  have hk : 0 < k := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  have hsq : k ^ 2 = a^2 * (2*l) := by dsimp [k]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : -l * levyInverseSquare a x = -(k^2)/(2*x^2) := by
    rw [hsq]; dsimp [levyInverseSquare]; ring
  simp_rw [he, smul_eq_mul]
  simpa only [k, neg_mul] using inverseSquare_gaussian_integral k hk

/-- The unique law on nonnegative times with transform exp(-a sqrt(2λ))
has exactly the displayed Lévy density. -/
theorem levy_density_of_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) (a : ℝ) (ha : 0 < a)
    (h : ∀ l : ℝ, 0 ≤ l → (∫ ω, Real.exp (-l*X ω) ∂P) = Real.exp (-a*Real.sqrt (2*l))) :
    P.map X = volume.withDensity (brownianLevyDensity a) := by
  rw [← gaussianInverseSquare_map_eq_levyDensity ha.ne']
  apply nonneg_law_eq_of_integer_laplace P (gaussianReal 0 1) X (levyInverseSquare a) hm
    (by unfold levyInverseSquare; fun_prop) hX (fun x => div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact fun n => (h n (Nat.cast_nonneg _)).trans (levy_inverse_square_laplace a ha n (Nat.cast_nonneg _)).symm

/-- Invert the stopped-exponential transform of the actual original-space hit
time. Its finite representative has the positive-time Lévy density. -/
theorem IsFrenchSourceBrownian.first_hit_density_by_laplace_inversion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a : ℝ) (ha : 0 < a) :
    let X := fun t ω => B t ω 0
    let T := brownianLevelHittingTime X a
    (∀ᵐ ω ∂P, T ω < ⊤) ∧
      P.map (fun ω => (T ω).toReal) = volume.withDensity (brownianLevyDensity a) := by
  let X := fun t ω => B t ω 0
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  let : P.IsComplete := hF.ambient_isComplete
  refine ⟨(brownianLevelHittingTime_finite_ae hX hm).mono (fun ω hω => (hω a).1), ?_⟩
  apply levy_density_of_laplace P _ (brownian_level_hit_real_measurable P X hm hX.cont a)
    (fun _ => ENNReal.toReal_nonneg) a ha
  exact bmhit_laplace_under_printed_convention P F hF hX hm a ha

end ProSto.Brownian
