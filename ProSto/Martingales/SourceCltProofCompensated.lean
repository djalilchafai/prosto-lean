import ProSto.Martingales.SourceCltProofRemainder

/-! Source-faithful endpoints for the compensated-exponential part of the
active proof of `tlcmart` (ch-martingales.tex lines 3038–3082).

Indexing convention (shared with the accepted modules): the source index
`k = 1,…,n` is represented by `k = 0,…,n-1`; `martingaleCltPrefix f k` is
`∑_{j<k} f j`. For one row `X` with filtration `ℱ`, the source objects are
`v_{n,k} = martingaleCltConditionalVariance P ℱ X (k-1)`,
`r_{n,k} = martingaleCltConditionalRemainder P ℱ X t (k-1)`,
`Y_{n,k} = martingaleCltCompensatedExponential P ℱ X t k`. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

/-! ### The compensated exponential `Y_{n,k}` (lines 3038–3053) -/

/-- `q := e^{av}(1 - av + r) - 1`, with `a = t²/2`. -/
def sourceCltQ (t v : ℝ) (r : ℂ) : ℂ :=
  Complex.exp (((t^2/2)*v : ℝ)) * (1 - (((t^2/2)*v : ℝ) : ℂ) + r) - 1

/-- `Y_{n,k} := e^{itS_{n,k} - a(1 - V_{n,k})}`; it equals `e^{-a}` at `k = 0`,
its exponent interpolates between `-a` and `itS_n - a(1-V_n)`, and
`Y_{n,k} = Y_{n,k-1} e^{itX_{n,k} + a v_{n,k}}`. -/
theorem source_clt_compensated_exponential
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) :
    let a : ℝ := t^2/2
    martingaleCltCompensatedExponential P ℱ X t k ω =
      Complex.exp (Complex.I * t * martingaleCltPrefix (fun j => X j ω) k -
        a * (1 - martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) k)) ∧
    martingaleCltCompensatedExponential P ℱ X t 0 ω = Complex.exp (-(a : ℂ)) ∧
    martingaleCltCompensatedExponential P ℱ X t (k+1) ω =
      martingaleCltCompensatedExponential P ℱ X t k ω *
        Complex.exp (Complex.I * t * X k ω + a * martingaleCltConditionalVariance P ℱ X k ω) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · simp only [martingaleCltCompensatedExponential, a]
    push_cast
    ring_nf
  · simp [martingaleCltCompensatedExponential, martingaleCltPrefix, a]
  · simp only [martingaleCltCompensatedExponential, martingaleCltPrefix, Finset.sum_range_succ, a,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The step identity `E(Y_{n,k} - Y_{n,k-1}) = E(Y_{n,k-1} q_{n,k})`, where
`q_{n,k} = e^{a v_{n,k}}(1 - a v_{n,k} + r_{n,k}) - 1`, obtained by conditioning on
`F_{k-1}`. Here `k < n` and `V_n ≤ C` a.s. -/
theorem source_clt_step_identity
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (hX2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j | ℱ j] =ᵐ[P] 0) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C)
    (k : ℕ) (hk : k < n) :
    (∫ ω, (martingaleCltCompensatedExponential P ℱ X t (k+1) ω -
      martingaleCltCompensatedExponential P ℱ X t k ω) ∂P) =
      ∫ ω, martingaleCltCompensatedExponential P ℱ X t k ω *
        sourceCltQ t (martingaleCltConditionalVariance P ℱ X k ω)
          (martingaleCltConditionalRemainder P ℱ X t k ω) ∂P := by
  obtain ⟨-, hstep⟩ := martingaleClt_compensated_step_identity P ℱ X hXs hX2 hmean n C t hV k hk
  rw [integral_sub (martingaleCltCompensatedExponential_integrable P ℱ X hXs n C t hV (k+1) hk)
    (martingaleCltCompensatedExponential_integrable P ℱ X hXs n C t hV k hk.le), hstep]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [martingaleCltCompensatedExponential_prev P ℱ X t k ω]
  simp only [martingaleCltCompensatedError, sourceCltQ]
  set Z := martingaleCltPredictableExponential P ℱ X t k ω
  set v := martingaleCltConditionalVariance P ℱ X k ω
  set r := martingaleCltConditionalRemainder P ℱ X t k ω
  have hinv : Complex.exp (-((t^2/2*v : ℝ) : ℂ)) * Complex.exp (((t^2/2)*v : ℝ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  push_cast at hinv ⊢
  linear_combination (-(Z * (1 - (t:ℂ)^2/2*v + r))) * hinv

/-! ### The constant `K = K_{t,C}` and the bound on `q` (lines 3054–3062) -/

/-- An admissible constant `K_{t,C} := a² e^{2aC}`. -/
def sourceCltK (t C : ℝ) : ℝ := (t^2/2)^2 * Real.exp ((t^2/2)*C) * Real.exp ((t^2/2)*C)

/-- `v ↦ e^{av}(1 - av) - 1` and its derivative vanish at `0`, and
`|e^{av}(1-av) - 1| ≤ K v²` on `[0, C]`, with `K = K_{t,C}`. -/
theorem source_clt_correction_quadratic (t C : ℝ) :
    let a : ℝ := t^2/2
    let g : ℝ → ℝ := fun v => Real.exp (a*v) * (1 - a*v) - 1
    g 0 = 0 ∧ HasDerivAt g 0 0 ∧ 0 ≤ sourceCltK t C ∧
      ∀ v ∈ Icc (0:ℝ) C, |g v| ≤ sourceCltK t C * v^2 := by
  intro a g
  have ha : 0 ≤ a := by positivity
  refine ⟨by simp [g], ?_, by unfold sourceCltK; positivity, fun v hv => ?_⟩
  · have h1 : HasDerivAt (fun v : ℝ => Real.exp (a*v)) (Real.exp (a*0) * a) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul a).exp
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => 1 - a*v) (-a) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul a).const_sub 1
      simpa using this
    have h3 := (h1.mul h2).sub_const 1
    convert h3 using 1
    simp
  · obtain ⟨hv0, hvC⟩ := hv
    have hc := martingaleCltVarianceCorrection_bound a v C ha hv0 hvC
    have hreal : martingaleCltVarianceCorrection a v =
        ((1 - a*v - Real.exp (-(a*v)) : ℝ) : ℂ) := by
      simp only [martingaleCltVarianceCorrection]
      push_cast
      ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hc
    have hg : g v = Real.exp (a*v) * (1 - a*v - Real.exp (-(a*v))) := by
      simp only [g]
      rw [mul_sub (Real.exp (a*v)) (1 - a*v), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (a*v) ≤ Real.exp (a*C) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvC ha)
    calc Real.exp (a*v) * |1 - a*v - Real.exp (-(a*v))|
        ≤ Real.exp (a*C) * ((a^2 * Real.exp (a*C)) * v^2) :=
          mul_le_mul he hc (abs_nonneg _) (Real.exp_pos _).le
      _ = sourceCltK t C * v^2 := by simp only [sourceCltK, a]; ring

/-- `|q| ≤ K v² + e^{aC}|r|` for `v ∈ [0, C]`. -/
theorem source_clt_q_bound (t C v : ℝ) (r : ℂ) (hv0 : 0 ≤ v) (hvC : v ≤ C) :
    ‖sourceCltQ t v r‖ ≤ sourceCltK t C * v^2 + Real.exp ((t^2/2)*C) * ‖r‖ := by
  obtain ⟨-, -, -, hK⟩ := source_clt_correction_quadratic t C
  have hgv := hK v ⟨hv0, hvC⟩
  have he : sourceCltQ t v r = ((Real.exp ((t^2/2)*v) * (1 - (t^2/2)*v) - 1 : ℝ) : ℂ) +
      Complex.exp (((t^2/2)*v : ℝ)) * r := by
    simp only [sourceCltQ]
    push_cast
    ring
  have hev : Real.exp ((t^2/2)*v) ≤ Real.exp ((t^2/2)*C) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvC (by positivity))
  rw [he]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_exp_ofReal]
  exact add_le_add hgv (mul_le_mul_of_nonneg_right hev (norm_nonneg r))

/-! ### The telescoping estimate (lines 3063–3076) -/

/-- Under `V_n ≤ C` a.s.: `|Y_{n,k}| ≤ e^{aC}` for `k ≤ n`, `|q_{n,k}| ≤ K v_{n,k}² + e^{aC}|r_{n,k}|`
a.s., and
`|E(Y_{n,n}) - e^{-a}| ≤ ∑_k |E(Y_{n,k} - Y_{n,k-1})|
  ≤ e^{aC}(K E(∑_k v_{n,k}²) + e^{aC} ∑_k E|r_{n,k}|)`. -/
theorem source_clt_compensated_chain
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (hX2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j | ℱ j] =ᵐ[P] 0) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) :
    let a : ℝ := t^2/2
    let Y := martingaleCltCompensatedExponential P ℱ X t
    (∀ k, k ≤ n → ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ Real.exp (a*C)) ∧
    (∀ k, k < n → ∀ᵐ ω ∂P, ‖sourceCltQ t (martingaleCltConditionalVariance P ℱ X k ω)
        (martingaleCltConditionalRemainder P ℱ X t k ω)‖ ≤
      sourceCltK t C * (martingaleCltConditionalVariance P ℱ X k ω)^2 +
        Real.exp (a*C) * ‖martingaleCltConditionalRemainder P ℱ X t k ω‖) ∧
    ‖(∫ ω, Y n ω ∂P) - Complex.exp (-(a : ℂ))‖ ≤
      ∑ k ∈ Finset.range n, ‖∫ ω, (Y (k+1) ω - Y k ω) ∂P‖ ∧
    (∑ k ∈ Finset.range n, ‖∫ ω, (Y (k+1) ω - Y k ω) ∂P‖) ≤
      Real.exp (a*C) * (sourceCltK t C *
        (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) +
        Real.exp (a*C) * ∑ k ∈ Finset.range n,
          ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) := by
  intro a Y
  have hYb (k : ℕ) (hk : k ≤ n) : ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ Real.exp (a*C) :=
    martingaleCltCompensatedExponential_norm_bound P ℱ X n C t hV k hk
  have hq (k : ℕ) (hk : k < n) : ∀ᵐ ω ∂P, ‖sourceCltQ t (martingaleCltConditionalVariance P ℱ X k ω)
        (martingaleCltConditionalRemainder P ℱ X t k ω)‖ ≤
      sourceCltK t C * (martingaleCltConditionalVariance P ℱ X k ω)^2 +
        Real.exp (a*C) * ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ := by
    filter_upwards [martingaleCltConditionalVariance_nonneg P ℱ X k,
      martingaleCltConditionalVariance_le_total P ℱ X n k hk, hV] with ω h0 h1 h2
    exact source_clt_q_bound t C _ _ h0 (h1.trans h2)
  have hYi (k : ℕ) (hk : k ≤ n) : Integrable (Y k) P :=
    martingaleCltCompensatedExponential_integrable P ℱ X hXs n C t hV k hk
  refine ⟨hYb, hq, ?_, ?_⟩
  · have h0 : (∫ ω, Y 0 ω ∂P) = Complex.exp (-(a : ℂ)) := by
      have : Y 0 = fun _ => Complex.exp (-(a : ℂ)) := by
        funext ω
        exact (source_clt_compensated_exponential P ℱ X t 0 ω).2.1
      rw [this]
      simp
    have htel : (∫ ω, Y n ω ∂P) - Complex.exp (-(a : ℂ)) =
        ∑ k ∈ Finset.range n, ∫ ω, (Y (k+1) ω - Y k ω) ∂P := by
      rw [← h0, ← Finset.sum_range_sub (fun k => ∫ ω, Y k ω ∂P) n]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [integral_sub (hYi (k+1) hk') (hYi k hk'.le)]
    rw [htel]
    exact norm_sum_le _ _
  · have hvi (k : ℕ) (hk : k < n) :
        Integrable (fun ω => (martingaleCltConditionalVariance P ℱ X k ω)^2) P :=
      martingaleCltConditionalVariance_square_integrable P ℱ X n C hV k hk
    have hstep (k : ℕ) (hk : k < n) : ‖∫ ω, (Y (k+1) ω - Y k ω) ∂P‖ ≤
        Real.exp (a*C) * (sourceCltK t C *
          (∫ ω, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) +
          Real.exp (a*C) * ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) := by
      rw [source_clt_step_identity P ℱ X hXs hX2 hmean n C t hV k hk]
      have hri : Integrable (fun ω => ‖martingaleCltConditionalRemainder P ℱ X t k ω‖) P :=
        integrable_condExp.norm
      have hg : Integrable (fun ω => Real.exp (a*C) * (sourceCltK t C *
          (martingaleCltConditionalVariance P ℱ X k ω)^2 +
          Real.exp (a*C) * ‖martingaleCltConditionalRemainder P ℱ X t k ω‖)) P :=
        (((hvi k hk).const_mul _).add (hri.const_mul _)).const_mul _
      apply (norm_integral_le_of_norm_le hg _).trans_eq
      · rw [integral_const_mul, integral_add ((hvi k hk).const_mul _)
          (hri.const_mul _), integral_const_mul, integral_const_mul]
      · filter_upwards [hYb k hk.le, hq k hk] with ω h1 h2
        rw [norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    apply (Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)).trans_eq
    rw [integral_finsetSum _ fun k hk => hvi k (Finset.mem_range.mp hk)]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Under the alternative hypothesis (`0 ≤ V_n ≤ C`, `E(L_n(ε)) → 0`), using part
(b) of `tlcm-trunc`, the right-hand side of the telescoping estimate tends to `0`,
hence `E(Y_{n,n}) → e^{-a}`. -/
theorem source_clt_compensated_limit
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n j, StronglyMeasurable[ℱ n (j+1)] (X n j))
    (hX2 : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, P[X n j | ℱ n j] =ᵐ[P] 0) (C : ℝ)
    (hb : ∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ X n ω ∧
        martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => Real.exp ((t^2/2)*C) * (sourceCltK t C *
        (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2 ∂P) +
        Real.exp ((t^2/2)*C) * ∑ k ∈ Finset.range n,
          ∫ ω, ‖martingaleCltConditionalRemainder P (ℱ n) (X n) t k ω‖ ∂P)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, martingaleCltCompensatedExponential P (ℱ n) (X n) t n ω ∂P)
      atTop (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ)))) := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hb 0).exists
    exact hω.1.trans hω.2
  have hXm (n k : ℕ) : Measurable (X n k) := ((hXs n k).mono ((ℱ n).le (k+1))).measurable
  have hbC (n : ℕ) : ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C :=
    (hb n).mono fun _ h => h.2
  have hsq := martingaleClt_bounded_variance_squares_tendsto P ℱ X hXm hX2 C hC hbC hL
  have hr := source_clt_remainder_sum_tendsto P ℱ X hXm hX2 C hC hbC hL t
  have hrhs := ((hsq.const_mul (sourceCltK t C)).add
    (hr.const_mul (Real.exp ((t^2/2)*C)))).const_mul (Real.exp ((t^2/2)*C))
  simp only [mul_zero, add_zero] at hrhs
  refine ⟨hrhs, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hrhs
  intro n
  obtain ⟨-, -, h1, h2⟩ := source_clt_compensated_chain P (ℱ n) (X n) (hXs n) (hX2 n) (hmean n)
    n C t (hbC n)
  exact h1.trans h2

/-! ### Conclusion (lines 3038–3040 and 3077–3082) -/

/-- `E(e^{itS_n - a(1-V_n)}) → e^{-a}`; since `V_n → 1` in probability and
`e^{-a(1-V_n)}` is uniformly bounded (by `e^{aC}`), it converges to `1` in `L¹`,
whence `E(e^{itS_n}) → e^{-a} = e^{-t²/2}` for every `t`, which is the goal
announced at lines 3038–3040 and yields `S_n → N(0,1)` in law. -/
theorem source_clt_characteristic_conclusion
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n j, StronglyMeasurable[ℱ n (j+1)] (X n j))
    (hX2 : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, P[X n j | ℱ n j] =ᵐ[P] 0) (C : ℝ)
    (hV : TendstoInMeasure P (martingaleCltArrayVariance P ℱ X) atTop (fun _ => 1))
    (hb : ∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ X n ω ∧
        martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) :
    (∀ t : ℝ, Tendsto (fun n => ∫ ω, martingaleCltCompensatedExponential P (ℱ n) (X n) t n ω ∂P)
      atTop (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ))))) ∧
    (∀ t : ℝ, ∀ n, ∀ᵐ ω ∂P,
      |Real.exp (-(t^2/2) * (1 - martingaleCltArrayVariance P ℱ X n ω))| ≤ Real.exp ((t^2/2)*C)) ∧
    (∀ t : ℝ, Tendsto (fun n => ∫ ω,
      |Real.exp (-(t^2/2) * (1 - martingaleCltArrayVariance P ℱ X n ω)) - 1| ∂P) atTop (𝓝 0)) ∧
    (∀ t : ℝ, Tendsto (fun n => ∫ ω, Complex.exp
      ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ))))) ∧
    TendstoInDistribution (fun n ω => martingaleCltPrefix (fun k => X n k ω) n)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hb 0).exists
    exact hω.1.trans hω.2
  have hbC (n : ℕ) : ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C :=
    (hb n).mono fun _ h => h.2
  have hVm (n : ℕ) : Measurable (martingaleCltArrayVariance P ℱ X n) := by
    have hk (k : ℕ) : Measurable (martingaleCltConditionalVariance P (ℱ n) (X n) k) :=
      ((stronglyMeasurable_condExp (m := ℱ n k) (μ := P)
        (f := fun ω => (X n k ω)^2)).mono ((ℱ n).le k)).measurable
    unfold martingaleCltArrayVariance martingaleCltPrefix
    exact Finset.measurable_sum _ fun k _ => hk k
  refine ⟨fun t => (source_clt_compensated_limit P ℱ X hXs hX2 hmean C hb hL t).2,
    fun t n => ?_, fun t => ?_,
    fun t => martingaleClt_characteristic_integral_limit P ℱ X hXs hX2 hmean C hC hbC hV hL t,
    martingaleClt_bounded_array_theorem P ℱ X hXs hX2 hmean C hC hbC hV hL⟩
  · filter_upwards [hbC n] with ω hω
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have ha : 0 ≤ t^2/2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hω ha]
  · have h := martingaleCltDamping_L1_tendsto P _ hVm hV C hbC t
    simpa [martingaleCltDamping, Real.norm_eq_abs] using h

end ProSto.Martingales
