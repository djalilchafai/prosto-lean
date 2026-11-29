import ProSto.Gaussian.GaussianIsotropicOrthogonal
import ProSto.Gaussian.GaussianIsotropicCanonicalProduct
import Mathlib.Topology.Instances.RealVectorSpace

/-! A characteristic-function solution of the Maxwell exercise on line 448
of the French Gaussian chapter. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ProSto.Gaussian

private theorem radial_exponential (f : ℝ → ℝ) (hc : Continuous f) (hz : f 0 = 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x * f y)
    (hb : f 1 ≤ 1) :
    ∃ k : ℝ, k ≤ 0 ∧ ∀ x, 0 ≤ x → f x = Real.exp (k * x) := by
  have hnat (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : f (m * x) = f x ^ m := by
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hm _ _ (by positivity) hx, ih, pow_succ]
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < f x := by
    have ht := hc.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat x)
    rw [hz] at ht
    obtain ⟨m, hm₁, hm₂⟩ := ((ht.eventually (lt_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0)).exists
    have h := hnat (x / m) (by positivity) m
    rw [show (m : ℝ) * (x / m) = x by field_simp [Nat.cast_ne_zero.mpr hm₂.ne']] at h
    rw [h]
    exact pow_pos hm₁ _
  let l := fun x => Real.log (f x)
  have hl (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : l (x+y) = l x + l y := by
    simp [l, hm x y hx hy, Real.log_mul (hp x hx).ne' (hp y hy).ne']
  let pos := fun x : ℝ => max x 0
  have hpos (x : ℝ) : 0 ≤ pos x := le_max_right _ _
  let L : ℝ →+ ℝ := {
    toFun := fun x => l (pos x) - l (pos (-x))
    map_zero' := by simp
    map_add' := by
      intro x y
      have he : (pos (x+y) + pos (-x)) + pos (-y) = (pos x + pos y) + pos (-(x+y)) := by
        simp only [pos, max_def]
        split_ifs <;> linarith
      have h := congrArg l he
      simp only [hl _ _ (add_nonneg (hpos _) (hpos _)) (hpos _), hl _ _ (hpos _) (hpos _)] at h
      linarith }
  have hpcont : Continuous pos := continuous_id.max continuous_const
  have hlog : Continuous (fun x => l (pos x)) :=
    (hc.comp hpcont).log (fun x => (hp _ (hpos x)).ne')
  have hLc : Continuous L := hlog.sub (hlog.comp continuous_neg)
  have he (x : ℝ) (hx : 0 ≤ x) : L x = l x := by
    simp [L, pos, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), l, hz]
  refine ⟨l 1, Real.log_nonpos (hp 1 zero_le_one).le hb, ?_⟩
  intro x hx
  have h := map_real_smul L hLc x 1
  simp only [smul_eq_mul, mul_one, he x hx, he 1 zero_le_one] at h
  rw [mul_comm, ← h]
  exact (Real.exp_log (hp x hx)).symm

/-- Orthogonal invariance and coordinate factorization force the characteristic
function along the squared radius to be an exponential, including the constant
one function. The proof uses no density or moment assumptions. -/
theorem maxwell_radial_characteristic_function {n : ℕ} (hn : 2 ≤ n)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hr : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ((Measure.pi μ).map (WithLp.toLp 2)).map U = (Measure.pi μ).map (WithLp.toLp 2)) :
    let ν := (Measure.pi μ).map (WithLp.toLp 2)
    ∃ v : NNReal, ∀ t, charFun ν t = Complex.exp (-((v : ℝ) * ‖t‖ ^ 2) / 2) := by
  classical
  let ν := (Measure.pi μ).map (WithLp.toLp 2)
  let E := EuclideanSpace ℝ (Fin n)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hrad (x y : E) (hxy : ‖x‖ = ‖y‖) : charFun ν x = charFun ν y := by
    let U := (Submodule.span ℝ {x-y})ᗮ.reflection
    have hU : U x = y := Submodule.reflection_sub hxy
    rw [← hU, gaussianIsotropic_invariant_charFun ν hr U]
  have hreal (x : E) : ((charFun ν x).re : ℂ) = charFun ν x :=
    Complex.conj_eq_iff_re.mp ((charFun_neg x).symm.trans (hrad (-x) x (norm_neg x)))
  let axis := fun (a : Fin n) (s : ℝ) => EuclideanSpace.single a (Real.sqrt s)
  have hnrm (a : Fin n) (s : ℝ) : ‖axis a s‖ = Real.sqrt s := by
    simp [axis, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  let f := fun s : ℝ => (charFun ν (axis i s)).re
  have hf : Continuous f := by
    apply Complex.continuous_re.comp
    apply (continuous_charFun (μ := ν)).comp
    have hIso : Isometry (fun a : ℝ => (EuclideanSpace.single i a : E)) :=
      fun x y => PiLp.edist_single_same 2 (fun _ : Fin n => ℝ) i x y
    exact hIso.continuous.comp Real.continuous_sqrt
  have hz : f 0 = 1 := by
    have h0 : axis i 0 = 0 := by simp [axis, EuclideanSpace.single, PiLp.single_eq_zero_iff]
    simp [f,h0]
  have hb : f 1 ≤ 1 := (Complex.re_le_norm _).trans (norm_charFun_le_one _)
  have hprod (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x+y) = f x * f y := by
    let a := axis i x
    let b := axis j y
    have hab : inner ℝ a b = 0 := by
      simp [a,b,axis,EuclideanSpace.inner_single_left,hij]
    have he : ‖a+b‖ = ‖axis i (x+y)‖ := by
      rw [hnrm, ← Real.sqrt_sq (norm_nonneg (a+b)),
        norm_add_sq_real, hab, mul_zero, add_zero, hnrm, hnrm,
        Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hsep : charFun ν (a+b) = charFun ν a * charFun ν b := by
      simp only [ν, charFun_pi, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp [a,b,axis,hij]
      · simp [a,b,axis,hk]
    have hφ := (hrad (a+b) (axis i (x+y)) he).symm.trans hsep
    rw [hrad b (axis i y) (by simp [b, hnrm]), ← hreal a, ← hreal (axis i y)] at hφ
    simpa [f, a] using congrArg Complex.re hφ
  obtain ⟨k,hk,hfexp⟩ := radial_exponential f hf hz hprod hb
  let v : NNReal := ⟨-2*k, by linarith⟩
  refine ⟨v, ?_⟩
  intro t
  have hray := hrad t (axis i (‖t‖ ^ 2)) (by rw [hnrm, Real.sqrt_sq (norm_nonneg _)])
  rw [hray, ← hreal]
  change (f (‖t‖ ^ 2) : ℂ) = _
  rw [hfexp _ (sq_nonneg _), Complex.ofReal_exp]
  congr 1
  change ((k * ‖t‖ ^ 2 : ℝ) : ℂ) = -(((-2*k : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) / 2
  push_cast
  ring

/-- Maxwell's law-level equivalence, with both directions proved using
characteristic functions and the standard deviation parameter from the source. -/
theorem maxwell_characteristic_proof {n : ℕ} (hn : 2 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] :
    ((∃ μ : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
        ν = (Measure.pi μ).map (WithLp.toLp 2)) ∧
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ν.map U = ν) ↔
    ∃ σ : NNReal, ν = multivariateGaussian 0 ((σ : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  constructor
  · rintro ⟨⟨μ, hμ, rfl⟩, hr⟩
    let (i : Fin n) : IsProbabilityMeasure (μ i) := hμ i
    obtain ⟨v, hv⟩ := maxwell_radial_characteristic_function hn μ hr
    refine ⟨NNReal.sqrt v, ?_⟩
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, gaussianIsotropic_canonical_product]
    apply Measure.ext_of_charFun
    funext t
    exact (hv t).trans (maxwellGaussianProductEuclidean_charFun n v t).symm
  · rintro ⟨σ, hν⟩
    rw [← NNReal.coe_pow, gaussianIsotropic_canonical_product] at hν
    refine ⟨⟨fun _ => gaussianReal 0 (σ ^ 2), fun _ => inferInstance, hν⟩, ?_⟩
    intro U
    apply Measure.ext_of_charFun
    funext t
    have hmap : charFun (ν.map U) t = charFun ν (U.symm t) := by
      rw [charFun_apply, integral_map U.continuous.measurable.aemeasurable (by fun_prop), charFun_apply]
      apply integral_congr_ae
      filter_upwards with x
      have he := U.inner_map_map x (U.symm t)
      simpa only [U.apply_symm_apply] using congrArg (fun s : ℝ => Complex.exp (s * Complex.I)) he
    rw [hmap, hν, maxwellGaussianProductEuclidean_charFun, maxwellGaussianProductEuclidean_charFun, U.symm.norm_map]

end ProSto.Gaussian
