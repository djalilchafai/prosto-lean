import ProSto.Martingales.MartingaleCltFullSourceTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Source-faithful endpoints for the characteristic-function remainder part of
the active proof of `tlcmart` (ch-martingales.tex lines 3005–3037).

Indexing convention (shared with the accepted modules): the source index
`k = 1,…,n` is represented by `k = 0,…,n-1`; `martingaleCltPrefix f k` is
`∑_{j<k} f j`. For one row `X` with filtration `ℱ`, the source objects are
`v_{n,k} = martingaleCltConditionalVariance P ℱ X (k-1)`,
`r_{n,k} = martingaleCltConditionalRemainder P ℱ X t (k-1)`,
`Y_{n,k} = martingaleCltCompensatedExponential P ℱ X t k`. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ComplexConjugate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Martingales

/-! ### The Taylor estimate on `R_t` (lines 3005–3016) -/

theorem source_exp_I_first_order (y : ℝ) (hy : 0 ≤ y) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y^2/2 := by
  let g : ℝ → ℂ := fun s => Complex.exp (s * Complex.I) - 1 - s * Complex.I
  let g' : ℝ → ℂ := fun s => Complex.exp (s * Complex.I) * Complex.I - Complex.I
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    have h2 := (h1.cexp).sub_const 1
    exact h2.sub h1
  have hB (s : ℝ) : HasDerivAt (fun s : ℝ => s^2/2) s s := by
    simpa using ((hasDerivAt_pow 2 s).div_const 2)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
    (f := g) (f' := g') (B := fun s => s^2/2) (B' := fun s => s)
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).hasDerivWithinAt) (by simp [g]) hB
    (fun s hs => by
      have hs0 : 0 ≤ s := hs.1
      have he : g' s = Complex.I * (Complex.exp (Complex.I * s) - 1) := by
        simp only [g']; ring_nf
      rw [he, norm_mul, Complex.norm_I, one_mul]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)
      rwa [Real.norm_eq_abs, abs_of_nonneg hs0] at this)
  exact hbound ⟨hy, le_rfl⟩

theorem source_exp_I_second_order_nonneg (y : ℝ) (hy : 0 ≤ y) :
    ‖Complex.exp (y * Complex.I) - (1 + y * Complex.I - (y : ℂ)^2/2)‖ ≤ y^3/6 := by
  let f : ℝ → ℂ := fun s => Complex.exp (s * Complex.I) - (1 + s * Complex.I - (s : ℂ)^2/2)
  let f' : ℝ → ℂ := fun s => Complex.exp (s * Complex.I) * Complex.I - Complex.I + s
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ)^2/2) (s : ℂ) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).div_const 2
      simpa using this
    have h2 := (h1.cexp).sub ((h1.const_add 1).sub h3)
    convert h2 using 1
    simp only [f']
    ring
  have hB (s : ℝ) : HasDerivAt (fun s : ℝ => s^3/6) (s^2/2) s := by
    have := ((hasDerivAt_pow 3 s).div_const 6)
    convert this using 1
    push_cast
    ring
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
    (f := f) (f' := f') (B := fun s => s^3/6) (B' := fun s => s^2/2)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).hasDerivWithinAt) (by simp [f]) hB
    (fun s hs => by
      have he : f' s = Complex.I * (Complex.exp (s * Complex.I) - 1 - s * Complex.I) := by
        simp only [f']
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [he, norm_mul, Complex.norm_I, one_mul]
      exact source_exp_I_first_order s hs.1)
  exact hbound ⟨hy, le_rfl⟩

/-- `|e^{iy} - (1 + iy - y²/2)| ≤ |y|³/6` for every real `y`. -/
theorem source_exp_I_second_order (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - (1 + y * Complex.I - (y : ℂ)^2/2)‖ ≤ |y|^3/6 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact source_exp_I_second_order_nonneg y hy
  · have h := source_exp_I_second_order_nonneg (-y) (by linarith)
    rw [abs_of_nonpos hy]
    have he : Complex.exp (y * Complex.I) - (1 + y * Complex.I - (y : ℂ)^2/2) =
        conj (Complex.exp ((-y : ℝ) * Complex.I) - (1 + (-y : ℝ) * Complex.I - ((-y : ℝ) : ℂ)^2/2)) := by
      rw [map_sub, ← Complex.exp_conj]
      simp only [map_sub, map_add, map_mul, map_one, map_div₀, map_pow, Complex.conj_ofReal,
        Complex.conj_I, map_ofNat]
      push_cast
      ring_nf
    rw [he, Complex.norm_conj]
    exact h

/-- With `a := t²/2`, the quantity `R_t(x) = e^{itx} - (1 + itx - a x²)` satisfies,
for every `δ > 0`, `|R_t(x)| ≤ |t|³δ/6 · x²` if `|x| ≤ δ` (Taylor) and
`|R_t(x)| ≤ (2/δ² + |t|/δ + a) x²` if `|x| > δ`, because
`|R_t(x)| ≤ 2 + |t||x| + a x²`. -/
theorem source_clt_remainder_estimate (t x δ : ℝ) (hδ : 0 < δ) :
    let a : ℝ := t^2/2
    martingaleCltCharacteristicRemainder t x =
      Complex.exp (Complex.I * t * x) - (1 + Complex.I * t * x - (a : ℂ) * x^2) ∧
    (|x| ≤ δ → ‖martingaleCltCharacteristicRemainder t x‖ ≤ |t|^3*δ/6 * x^2) ∧
    (δ < |x| → ‖martingaleCltCharacteristicRemainder t x‖ ≤ (2/δ^2 + |t|/δ + a) * x^2) ∧
    ‖martingaleCltCharacteristicRemainder t x‖ ≤ 2 + |t| * |x| + a*x^2 := by
  intro a
  refine ⟨?_, fun hx => ?_, fun hx => martingaleClt_characteristic_large_remainder t x δ hδ hx,
    martingaleClt_characteristic_coarse_remainder t x⟩
  · simp only [martingaleCltCharacteristicRemainder, a]
    push_cast
    ring_nf
  · have h := source_exp_I_second_order (t*x)
    have he : martingaleCltCharacteristicRemainder t x =
        Complex.exp ((t*x : ℝ) * Complex.I) - (1 + (t*x : ℝ) * Complex.I - ((t*x : ℝ) : ℂ)^2/2) := by
      simp only [martingaleCltCharacteristicRemainder]
      push_cast
      ring
    rw [he]
    apply h.trans
    rw [abs_mul, mul_pow]
    have hx3 : |x|^3 ≤ δ * x^2 := by
      have := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      nlinarith [sq_abs x, abs_nonneg x]
    have ht : 0 ≤ |t|^3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hx3 ht]

/-- The two cases combined with the tail indicator. -/
theorem source_clt_remainder_two_scale (t x δ : ℝ) (hδ : 0 < δ) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤
      |t|^3*δ/6 * x^2 + (2/δ^2 + |t|/δ + t^2/2) * martingaleCltTailSquare δ x := by
  obtain ⟨-, hs, hl, -⟩ := source_clt_remainder_estimate t x δ hδ
  unfold martingaleCltTailSquare
  by_cases hx : δ < |x|
  · rw [ite_eq_left hx]
    exact (hl hx).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right hx, mul_zero, add_zero]
    exact hs (le_of_not_gt hx)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

/-! ### Conditional characteristic function (lines 3017–3024) -/

/-- Since `E(X_{n,k} | F_{k-1}) = 0`,
`E(e^{itX_{n,k}} | F_{k-1}) = 1 - a v_{n,k} + r_{n,k}` with
`r_{n,k} := E(R_t(X_{n,k}) | F_{k-1})`. -/
theorem source_clt_conditional_characteristic
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0) (t : ℝ) (k : ℕ) :
    martingaleCltConditionalRemainder P ℱ X t k =
      P[(fun ω => martingaleCltCharacteristicRemainder t (X k ω)) | ℱ k] ∧
    P[(fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)) | ℱ k] =ᵐ[P]
      fun ω => 1 - ((t^2/2 : ℝ) : ℂ) * (martingaleCltConditionalVariance P ℱ X k ω : ℂ) +
        martingaleCltConditionalRemainder P ℱ X t k ω :=
  ⟨rfl, martingaleClt_conditional_characteristic_expansion P ℱ X hXm hX2 hmean t k⟩

/-! ### Remainder sum (lines 3025–3037) -/

/-- `∑_k E|r_{n,k}| ≤ |t|³δ/6 E(V_n) + (2/δ² + |t|/δ + a) E(L_n(δ))` for all `δ > 0`. -/
theorem source_clt_remainder_sum_bound
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (t δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) ≤
      |t|^3*δ/6 * (∫ ω, martingaleCltPrefix
        (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ∂P) +
      (2/δ^2+|t|/δ+t^2/2)*(∫ ω, martingaleCltPrefix
        (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n ∂P) := by
  let A := |t|^3*δ/6
  let B := 2/δ^2+|t|/δ+t^2/2
  have hk (k : ℕ) : (∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) ≤
      A*(∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P) +
      B*(∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P) := by
    have hR := martingaleCltCharacteristicRemainder_integrable P (X k) (hXm k) (hX2 k) t
    have htail := martingaleCltTailSquare_integrable P (X k) (hXm k) (hX2 k) δ
    have hu : Integrable (fun ω => A*(X k ω)^2 + B*martingaleCltTailSquare δ (X k ω)) P :=
      ((hX2 k).integrable_sq.const_mul A).add (htail.const_mul B)
    have hi : (∫ ω, ‖martingaleCltCharacteristicRemainder t (X k ω)‖ ∂P) ≤
        ∫ ω, A*(X k ω)^2 + B*martingaleCltTailSquare δ (X k ω) ∂P :=
      integral_mono_ae hR.norm hu
        (.of_forall fun ω => source_clt_remainder_two_scale t (X k ω) δ hδ)
    have hv : (∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P) =
        ∫ ω, (X k ω)^2 ∂P := integral_condExp (ℱ.le k)
    have hl : (∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P) =
        ∫ ω, martingaleCltTailSquare δ (X k ω) ∂P := integral_condExp (ℱ.le k)
    apply (integral_norm_condExp_le (μ := P) (m := ℱ k)
      (fun ω => martingaleCltCharacteristicRemainder t (X k ω))).trans
    rw [hv, hl]
    apply hi.trans_eq
    rw [integral_add ((hX2 k).integrable_sq.const_mul A) (htail.const_mul B),
      integral_const_mul, integral_const_mul]
  apply (Finset.sum_le_sum (s := Finset.range n) (fun k _ => hk k)).trans_eq
  have hv : (∫ ω, martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω, martingaleCltConditionalVariance P ℱ X k ω ∂P :=
    integral_finsetSum _ (fun _ _ => integrable_condExp)
  have hl : (∫ ω, martingaleCltPrefix
      (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω, martingaleCltConditionalTail P ℱ X δ k ω ∂P :=
    integral_finsetSum _ (fun _ _ => integrable_condExp)
  rw [hv, hl]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, A, B]

/-- Using `0 ≤ V_n ≤ C` and `E(L_n(δ)) → 0` (part (a) of `tlcm-trunc`), first
`n → ∞` then `δ → 0`: `∑_k E|r_{n,k}| → 0`. -/
theorem source_clt_remainder_sum_tendsto
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ n, ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      ∫ ω, ‖martingaleCltConditionalRemainder P (ℱ n) (X n) t k ω‖ ∂P) atTop (𝓝 0) := by
  let D := |t|^3/6*C
  let B := fun δ : ℝ => 2/δ^2+|t|/δ+t^2/2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply martingaleClt_two_scale_squeeze _ _ D hD B
    (fun δ hδ => by dsimp [B]; positivity)
    (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω => norm_nonneg _)
    (fun δ hδ n => ?_) (fun δ hδ _ n => ?_) hL
  · apply integral_nonneg_of_ae
    exact (martingaleCltArrayLindeberg_nonneg_le_variance P ℱ X hXm hX2 δ n).mono fun _ h => h.1
  · have hi : Integrable (martingaleCltArrayVariance P ℱ X n) P := by
      unfold martingaleCltArrayVariance martingaleCltPrefix
      exact integrable_finsetSum (Finset.range n) (fun _ _ => integrable_condExp)
    have hmean : (∫ ω, martingaleCltArrayVariance P ℱ X n ω ∂P) ≤ C := by
      simpa using integral_mono_ae hi (integrable_const C) (hV n)
    apply (source_clt_remainder_sum_bound P (ℱ n) (X n) (hXm n) (hX2 n) t δ hδ n).trans
    have hmul := mul_le_mul_of_nonneg_left hmean (show 0 ≤ |t|^3*δ/6 by positivity)
    dsimp only [D, B, martingaleCltArrayVariance, martingaleCltArrayLindeberg] at hmul ⊢
    nlinarith

end ProSto.Martingales
