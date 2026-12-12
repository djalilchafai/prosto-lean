import ProSto.Poisson.SourceImmigrationDeathSemigroup
import ProSto.Poisson.SourceCtmcUnboundedKernelIdentification

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal unitInterval Topology

/-! ch-poisson.tex 2143–2188 (M/M/∞ / immigration–death queue): identification of the
transition function of the actual continuous-time chain with the explicit kernels.

For the actual jump construction `C` (embedded chain with kernel
`P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`, exponential clocks of rates `λ + nμ`,
non-explosive), `λ, μ > 0`, and every state `n` charged by the initial law:

* `P_t(n,m) = ℙ(X_t = m | X_0 = n) = (Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ))({m})`;
* this is also `Loi(X_t | X_0 = n)` for the atom process of lines 2123–2127;
* `P_t(n,m) → Poi(λ/μ)({m})`, and `X_0 ∼ Poi(λ/μ)` implies `X_t ∼ Poi(λ/μ)`.

Proof (analytic, no rate bound): the explicit kernel `t ↦ P_t(n,m)` satisfies the backward
Kolmogorov equation `∂_t P_t(n,m) = λ(P_t(n+1,m)-P_t(n,m)) + nμ(P_t(n-1,m)-P_t(n,m))`
(direct differentiation of the finite sum), hence the backward first-jump integral equation;
the minimal kernel `P̄_t = ∑_k P^{(k)}_t` lies below every nonnegative solution of that
equation; the actual transition function equals `P̄_t` (`ctmc_transitionKernel_eq_minKernel`);
both rows have total mass `1` (non-explosion, resp. explicit computation), so they coincide. -/

noncomputable section
namespace ProSto.Poisson

/-- Shift of a sequence: `(Sf)(0) = 0`, `(Sf)(i+1) = f i`. -/
def mmSh (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => f i

/-- `G(p,r,n,m) = (Bin(n,p) * Poi(r))({m})` as a finite sum, for real parameters. -/
def mmG (p r : ℝ) (n m : ℕ) : ℝ := ∑ x ∈ antidiagonal m, mmBinW n p x.1 * poiW r x.2

theorem mmKer_eq_mmG (lam mu t : ℝ) (n m : ℕ) :
    mmKer lam mu t n m = mmG (mmP mu t) (mmR lam mu t) n m := rfl

theorem sum_antidiagonal_mmSh_left (f g : ℕ → ℝ) (m : ℕ) :
    ∑ x ∈ antidiagonal m, mmSh f x.1 * g x.2 =
      mmSh (fun m => ∑ x ∈ antidiagonal m, f x.1 * g x.2) m := by
  cases m with
  | zero => simp [mmSh]
  | succ k =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [mmSh]

theorem sum_antidiagonal_mmSh_right (f g : ℕ → ℝ) (m : ℕ) :
    ∑ x ∈ antidiagonal m, f x.1 * mmSh g x.2 =
      mmSh (fun m => ∑ x ∈ antidiagonal m, f x.1 * g x.2) m := by
  cases m with
  | zero => simp [mmSh]
  | succ k =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp [mmSh]

theorem poiW_hasDerivAt (r : ℝ) (j : ℕ) :
    HasDerivAt (fun r => poiW r j) (mmSh (poiW r) j - poiW r j) r := by
  have h := ((hasDerivAt_id r).neg.exp.mul ((hasDerivAt_id r).pow j)).div_const
    (j.factorial : ℝ)
  have hf : (fun r => poiW r j) = fun r => exp (-id r) * id r ^ j / (j.factorial : ℝ) := by
    funext r; simp [poiW]
  rw [hf]
  convert h using 1
  cases j with
  | zero => simp [mmSh, poiW]
  | succ k =>
    simp only [mmSh, poiW, id, Pi.neg_apply, Pi.pow_apply, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.add_sub_cancel]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem mmBinW_pascal (n : ℕ) (p : ℝ) (i : ℕ) :
    mmBinW (n + 1) p i = p * mmSh (mmBinW n p) i + (1 - p) * mmBinW n p i := by
  cases i with
  | zero => simp [mmSh, mmBinW, pow_succ]; ring
  | succ k =>
    simp only [mmSh, mmBinW]
    rcases Nat.lt_or_ge n k with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.choose_eq_zero_of_lt h,
        Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
      simp
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      simp [pow_succ]; ring
    · rw [Nat.choose_succ_succ', show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega,
        show n - k = (n - (k + 1)) + 1 by omega]
      push_cast
      ring

theorem mmBinW_hasDerivAt (n : ℕ) (p : ℝ) (i : ℕ) :
    HasDerivAt (fun p => mmBinW (n + 1) p i)
      (((n : ℝ) + 1) * (mmSh (mmBinW n p) i - mmBinW n p i)) p := by
  have h := (((hasDerivAt_id p).pow i).const_mul ((n + 1).choose i : ℝ)).mul
    (((hasDerivAt_id p).const_sub 1).pow (n + 1 - i))
  have hf : (fun p => mmBinW (n + 1) p i) =
      fun p => ((n + 1).choose i : ℝ) * id p ^ i * (1 - id p) ^ (n + 1 - i) := by
    funext p; simp [mmBinW]
  rw [hf]
  convert h using 1
  cases i with
  | zero => simp [mmSh, mmBinW]
  | succ k =>
    simp only [mmSh, mmBinW, id, Pi.pow_apply]
    rcases Nat.lt_or_ge n k with hk | hk
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.choose_eq_zero_of_lt hk,
        Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
      simp
    have h1 : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h2 : (n.choose (k + 1) : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose (k + 1) : ℝ) * ((n - k : ℕ) : ℝ) := by
      have := Nat.choose_mul_succ_eq n (k + 1)
      rw [show n + 1 - (k + 1) = n - k by omega] at this
      exact_mod_cast this
    rw [show n + 1 - (k + 1) = n - k by omega]
    rcases Nat.eq_or_lt_of_le hk with h' | h'
    · subst h'
      simp [Nat.choose_succ_self]
    · obtain ⟨d, hd⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
      rw [hd, show n - (k + 1) = d by omega]
      rw [hd] at h2
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast at h2 ⊢
      linear_combination (p ^ k * (1 - p) ^ d * (1 - p)) * h1 - (p ^ k * p * (1 - p) ^ d) * h2

theorem mmBinW_zero_fun (i : ℕ) : (fun p => mmBinW 0 p i) = fun _ => if i = 0 then 1 else 0 := by
  funext p
  cases i with
  | zero => simp [mmBinW]
  | succ k => simp [mmBinW]

theorem mmBinW_hasDerivAt' (n : ℕ) (p : ℝ) (i : ℕ) :
    HasDerivAt (fun p => mmBinW n p i)
      ((n : ℝ) * (mmSh (mmBinW (n - 1) p) i - mmBinW (n - 1) p i)) p := by
  cases n with
  | zero =>
    rw [mmBinW_zero_fun]
    simpa using hasDerivAt_const p (if i = 0 then (1 : ℝ) else 0)
  | succ n =>
    have := mmBinW_hasDerivAt n p i
    simpa using this

theorem mmG_succ (p r : ℝ) (n m : ℕ) :
    mmG p r (n + 1) m = p * mmSh (mmG p r n) m + (1 - p) * mmG p r n m := by
  unfold mmG
  simp_rw [mmBinW_pascal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_antidiagonal_mmSh_left]

theorem mmG_comp_hasDerivAt {p r : ℝ → ℝ} {p' r' t : ℝ} (hp : HasDerivAt p p' t)
    (hr : HasDerivAt r r' t) (n m : ℕ) :
    HasDerivAt (fun t => mmG (p t) (r t) n m)
      (p' * n * (mmSh (mmG (p t) (r t) (n - 1)) m - mmG (p t) (r t) (n - 1) m) +
        r' * (mmSh (mmG (p t) (r t) n) m - mmG (p t) (r t) n m)) t := by
  have h := HasDerivAt.sum (u := antidiagonal m) (x := t)
    (A := fun x t => mmBinW n (p t) x.1 * poiW (r t) x.2)
    (fun x _ => ((mmBinW_hasDerivAt' n (p t) x.1).comp t hp).mul
      ((poiW_hasDerivAt (r t) x.2).comp t hr))
  unfold mmG
  convert h using 1
  · funext t; simp
  rw [← sum_antidiagonal_mmSh_left, ← sum_antidiagonal_mmSh_right, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  ring

theorem mmP_hasDerivAt' (mu t : ℝ) : HasDerivAt (fun t => mmP mu t) (-mu * mmP mu t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(mu * t)) (-mu) t := by
    convert ((hasDerivAt_id' t).const_mul mu).neg using 1; ring
  have := h1.exp
  unfold mmP; convert this using 1; ring

theorem mmR_hasDerivAt' (lam mu t : ℝ) (hm : mu ≠ 0) :
    HasDerivAt (fun t => mmR lam mu t) (lam * mmP mu t) t := by
  have := (((mmP_hasDerivAt' mu t).const_sub 1).const_mul lam).div_const mu
  have he : (fun t => mmR lam mu t) = fun t => lam * (1 - mmP mu t) / mu := rfl
  rw [he]; convert this using 1; field_simp

/-- Backward Kolmogorov equation for the explicit kernels, at every real time:
`∂_t P_t(n,m) = λ(P_t(n+1,m) - P_t(n,m)) + nμ(P_t(n-1,m) - P_t(n,m)) = (Q P_t)(n,m)`. -/
theorem mmKer_backward (lam mu : ℝ) (hm : mu ≠ 0) (t : ℝ) (n m : ℕ) :
    HasDerivAt (fun t => mmKer lam mu t n m)
      (lam * (mmKer lam mu t (n + 1) m - mmKer lam mu t n m) +
        n * mu * (mmKer lam mu t (n - 1) m - mmKer lam mu t n m)) t := by
  have h := mmG_comp_hasDerivAt (mmP_hasDerivAt' mu t) (mmR_hasDerivAt' lam mu t hm) n m
  simp only [mmKer_eq_mmG]
  convert h using 1
  rw [mmG_succ]
  cases n with
  | zero => simp; ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [mmG_succ (mmP mu t) (mmR lam mu t) k m]
    push_cast
    ring

theorem mmKer_continuous (lam mu : ℝ) (hm : mu ≠ 0) (n m : ℕ) :
    Continuous (fun t => mmKer lam mu t n m) :=
  continuous_iff_continuousAt.2 fun t => (mmKer_backward lam mu hm t n m).continuousAt

/-- Backward (first-jump) integral equation for the explicit kernels, real form:
`P_t(n,m) = 1_{n=m} e^{-a t} + ∫_0^t e^{-a s} (λ P_{t-s}(n+1,m) + nμ P_{t-s}(n-1,m)) ds`,
`a = λ + nμ`. -/
theorem mmKer_integral (lam mu : ℝ) (hm : mu ≠ 0) (t : ℝ) (n m : ℕ) :
    mmKer lam mu t n m = (if n = m then exp (-((lam + n * mu) * t)) else 0) +
      ∫ s in (0 : ℝ)..t, exp (-((lam + n * mu) * s)) *
        (lam * mmKer lam mu (t - s) (n + 1) m + n * mu * mmKer lam mu (t - s) (n - 1) m) := by
  set a := lam + n * mu with ha
  set g : ℝ → ℝ := fun u => lam * mmKer lam mu u (n + 1) m + n * mu * mmKer lam mu u (n - 1) m
    with hg
  have hgc : Continuous g :=
    (continuous_const.mul (mmKer_continuous lam mu hm _ _)).add
      (continuous_const.mul (mmKer_continuous lam mu hm _ _))
  have hd : ∀ u, HasDerivAt (fun u => exp (a * u) * mmKer lam mu u n m) (exp (a * u) * g u) u := by
    intro u
    have h1 : HasDerivAt (fun u => exp (a * u)) (exp (a * u) * a) u := by
      have := ((hasDerivAt_id' u).const_mul a).exp
      convert this using 1; ring
    convert h1.mul (mmKer_backward lam mu hm u n m) using 1
    simp only [hg, ha]; ring
  have hFTC : ∫ u in (0 : ℝ)..t, exp (a * u) * g u =
      exp (a * t) * mmKer lam mu t n m - (if n = m then 1 else 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (((by fun_prop : Continuous fun u => exp (a * u)).mul hgc).intervalIntegrable _ _)]
    simp [mmKer_zero]
  have hsub : ∫ s in (0 : ℝ)..t, exp (-(a * s)) * g (t - s) =
      exp (-(a * t)) * ∫ u in (0 : ℝ)..t, exp (a * u) * g u := by
    calc ∫ s in (0 : ℝ)..t, exp (-(a * s)) * g (t - s)
        = ∫ s in (0 : ℝ)..t, exp (-(a * t)) * (exp (a * (t - s)) * g (t - s)) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ = exp (-(a * t)) * ∫ s in (0 : ℝ)..t, exp (a * (t - s)) * g (t - s) :=
          intervalIntegral.integral_const_mul _ _
      _ = exp (-(a * t)) * ∫ u in (0 : ℝ)..t, exp (a * u) * g u := by
          rw [intervalIntegral.integral_comp_sub_left (fun u => exp (a * u) * g u) t]
          simp
  change mmKer lam mu t n m = (if n = m then exp (-(a * t)) else 0) +
    ∫ s in (0 : ℝ)..t, exp (-(a * s)) * g (t - s)
  rw [hsub, hFTC]
  have he : exp (-(a * t)) * exp (a * t) = 1 := by rw [← Real.exp_add]; simp
  split_ifs <;> linear_combination (-(mmKer lam mu t n m)) * he

/-! ### Minimality of the first-jump series -/

theorem finset_sum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (N : ℕ)
    (G : ℕ → α → ℝ≥0∞) :
    ∑ i ∈ range N, ∫⁻ s, G i s ∂μ ≤ ∫⁻ s, ∑ i ∈ range N, G i s ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add_left ih _).trans (le_lintegral_add _ _)

/-- The minimal kernel `P̄_t = ∑_n P^{(n)}_t` lies below every nonnegative solution
of the backward first-jump inequality. -/
theorem ctmcMinKernel_le_of_backward {E : Type*} [Countable E] (rate : E → ℝ)
    (K : E → E → ℝ≥0∞) (f : ℝ → E → E → ℝ≥0∞)
    (hf : ∀ t, 0 ≤ t → ∀ x y, ctmcMinTerm rate K 0 t x y + ∫⁻ s in Ioc 0 t,
      exponentialPDF (rate x) s * ∑' z, K x z * f (t - s) z y ≤ f t x y) :
    ∀ t, 0 ≤ t → ∀ x y, ctmcMinKernel rate K t x y ≤ f t x y := by
  have hN : ∀ N : ℕ, ∀ t, 0 ≤ t → ∀ x y, ∑ n ∈ range N, ctmcMinTerm rate K n t x y ≤ f t x y := by
    intro N
    induction N with
    | zero => intro t _ x y; simp
    | succ N ih =>
      intro t ht x y
      rw [Finset.sum_range_succ', add_comm]
      refine le_trans (add_le_add_right ?_ _) (hf t ht x y)
      simp_rw [ctmcMinTerm_succ]
      refine (finset_sum_lintegral_le _ N _).trans (setLIntegral_mono' measurableSet_Ioc
        fun s hs => ?_)
      rw [← Finset.mul_sum]
      gcongr
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_le_tsum fun z => ?_
      rw [← Finset.mul_sum]
      gcongr
      exact ih (t - s) (by linarith [hs.2]) z y
  intro t ht x y
  unfold ctmcMinKernel
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => hN N t ht x y

/-! ### The explicit kernel solves the backward first-jump equation -/

theorem mmKer_nonneg (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 < mu) {t : ℝ} (ht : 0 ≤ t) (n m : ℕ) :
    0 ≤ mmKer lam mu t n m := by
  rw [mmKer_eq_measure lam mu hl hm ht]; exact measureReal_nonneg

theorem immigrationDeathKernel_tsum_mul (lam mu : ℝ) (hl : 0 < lam) (hm : 0 ≤ mu) (n : ℕ)
    (g : ℕ → ℝ≥0∞) :
    ∑' z, immigrationDeathKernel lam mu n z * g z =
      ENNReal.ofReal (lam / (lam + n * mu)) * g (n + 1) +
        ENNReal.ofReal (n * mu / (lam + n * mu)) * g (n - 1) := by
  have hK := (source_immigrationDeath_kernel lam mu hl hm).2.2.1 n
  simp_rw [hK, add_mul, ite_mul, zero_mul]
  rw [tsum_add, tsum_ite_eq]
  congr 1
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_right_cancel_iff, Nat.add_sub_cancel]
    exact tsum_ite_eq k _

/-- For `t ≥ 0`, `F_t(n,m) = ofReal (P_t(n,m))` (explicit kernel) satisfies the backward
first-jump equation of the M/M/∞ chain (rates `λ + nμ`, kernel `immigrationDeathKernel`). -/
theorem mmKer_backward_lintegral (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) {t : ℝ} (ht : 0 ≤ t)
    (n m : ℕ) :
    ctmcMinTerm (immigrationDeathRate lam mu) (immigrationDeathKernel lam mu) 0 t n m +
      ∫⁻ s in Ioc 0 t, exponentialPDF (immigrationDeathRate lam mu n) s *
        ∑' z, immigrationDeathKernel lam mu n z * ENNReal.ofReal (mmKer lam mu (t - s) z m) =
      ENNReal.ofReal (mmKer lam mu t n m) := by
  set a := lam + n * mu with ha
  have hapos : 0 < a := by positivity
  set h : ℝ → ℝ := fun s => exp (-(a * s)) *
    (lam * mmKer lam mu (t - s) (n + 1) m + n * mu * mmKer lam mu (t - s) (n - 1) m) with hh
  have hcont : Continuous h := by
    have h1 : Continuous fun s => mmKer lam mu (t - s) (n + 1) m :=
      (mmKer_continuous lam mu hm.ne' (n + 1) m).comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun s => mmKer lam mu (t - s) (n - 1) m :=
      (mmKer_continuous lam mu hm.ne' (n - 1) m).comp (continuous_const.sub continuous_id)
    exact (by fun_prop : Continuous fun s => exp (-(a * s))).mul
      ((continuous_const.mul h1).add (continuous_const.mul h2))
  have hnn : ∀ s, s ≤ t → 0 ≤ h s := fun s hs => mul_nonneg (exp_pos _).le
    (add_nonneg (mul_nonneg hl.le (mmKer_nonneg lam mu hl.le hm (by linarith) _ _))
      (mul_nonneg (by positivity) (mmKer_nonneg lam mu hl.le hm (by linarith) _ _)))
  have hint : ∫⁻ s in Ioc 0 t, exponentialPDF (immigrationDeathRate lam mu n) s *
      ∑' z, immigrationDeathKernel lam mu n z * ENNReal.ofReal (mmKer lam mu (t - s) z m) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (h s) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [immigrationDeathKernel_tsum_mul lam mu hl hm.le, exponentialPDF_of_nonneg hs.1.le]
    have hk1 := mmKer_nonneg lam mu hl.le hm (by linarith [hs.2] : 0 ≤ t - s) (n + 1) m
    have hk2 := mmKer_nonneg lam mu hl.le hm (by linarith [hs.2] : 0 ≤ t - s) (n - 1) m
    have hc1 : 0 ≤ lam / a := by positivity
    have hc2 : 0 ≤ n * mu / a := by positivity
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_add (mul_nonneg hc1 hk1) (mul_nonneg hc2 hk2),
      ← ENNReal.ofReal_mul (mul_nonneg (by simp only [immigrationDeathRate]; positivity) (Real.exp_pos _).le)]
    congr 1
    simp only [hh, immigrationDeathRate, ← ha]
    field_simp
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => hnn s hs.2)),
    ← intervalIntegral.integral_of_le ht, mmKer_integral lam mu hm.ne' t n m, ctmcMinTerm_zero]
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, h s :=
    intervalIntegral.integral_nonneg ht fun s hs => hnn s hs.2
  simp only [immigrationDeathRate, ← ha]
  split_ifs with hnm
  · rw [ENNReal.ofReal_add (exp_pos _).le hI]
  · rw [zero_add, zero_add]

/-! ### Identification with the actual chain -/

theorem ennreal_eq_of_le_of_tsum_eq_one (a b : ℕ → ℝ≥0∞) (hab : ∀ m, a m ≤ b m)
    (ha : ∑' m, a m = 1) (hb : ∑' m, b m = 1) (m : ℕ) : a m = b m := by
  have hsplit : ∑' m, b m = ∑' m, a m + ∑' m, (b m - a m) := by
    rw [← tsum_add]
    exact tsum_congr fun m => (add_tsub_cancel_of_le (hab m)).symm
  rw [ha, hb] at hsplit
  have h0 : ∑' m, (b m - a m) = 0 := by
    have h1 : (1 : ℝ≥0∞) + ∑' m, (b m - a m) = 1 + 0 := by rw [add_zero]; exact hsplit.symm
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
  have := tsum_eq_zero_iff.1 h0 m
  exact le_antisymm (hab m) (tsub_eq_zero_iff_le.1 this)

theorem mmKer_ofReal_tsum (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑' m, ENNReal.ofReal (mmKer lam mu t n m) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mmKer_nonneg lam mu hl.le hm ht n m)
    (mmKer_row_hasSum lam mu t n).summable, (mmKer_row_hasSum lam mu t n).tsum_eq,
    ENNReal.ofReal_one]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual chain of lines 2146–2149 and 2163–2168: an embedded chain with kernel
`immigrationDeathKernel` and clocks `A(x,k) ∼ Exp(λ + xμ)`, independent; non-explosion is
supplied by the accepted recurrence argument (`source_immigrationDeath_nonexplosion`). -/
def immigrationDeathConstruction (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (Z : ProSto.Markov.SourceMarkovProcess Ω ℕ) (hP : Z.transition = immigrationDeathKernel lam mu)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (immigrationDeathRate lam mu q.1)) Z.measure)
    (hiA : iIndepFun A Z.measure) (hZA : IndepFun Z.trajectory (fun ω q => A q ω) Z.measure) :
    SourceCtmcOriginalConstruction Ω ℕ where
  chain := Z
  waits := A
  measurable_waits := hA
  rate := immigrationDeathRate lam mu
  rate_pos := (source_immigrationDeath_kernel lam mu hl hm.le).1
  wait_law := hlaw
  independent_waits := hiA
  independent_chain_waits := hZA
  nonexplosion := (source_immigrationDeath_nonexplosion lam mu hl hm Z hP A hA hlaw hiA hZA).mono
    fun _ h => h.1

/-- The construction above has the source data: rates `λ + nμ` and kernel `P`. -/
theorem immigrationDeathConstruction_data (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (Z : ProSto.Markov.SourceMarkovProcess Ω ℕ) (hP : Z.transition = immigrationDeathKernel lam mu)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (immigrationDeathRate lam mu q.1)) Z.measure)
    (hiA : iIndepFun A Z.measure) (hZA : IndepFun Z.trajectory (fun ω q => A q ω) Z.measure) :
    (immigrationDeathConstruction lam mu hl hm Z hP A hA hlaw hiA hZA).rate =
        immigrationDeathRate lam mu ∧
      (immigrationDeathConstruction lam mu hl hm Z hP A hA hlaw hiA hZA).chain.transition =
        immigrationDeathKernel lam mu :=
  ⟨rfl, hP⟩

/-- The transition function `P_t(n,m) = ℙ(X_t = m | X_0 = n)` of the actual chain built
from the rates `λ + nμ` and the kernel `immigrationDeathKernel` equals the explicit
kernel, for every state `n` charged by the initial law. -/
theorem immigrationDeath_transitionKernel_eq_mmKer (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu) (t : ℝ≥0) (n : ℕ)
    (hn : C.chain.initialLaw n ≠ 0) (m : ℕ) :
    C.transitionKernel t n m = ENNReal.ofReal (mmKer lam mu t n m) := by
  have hle : ∀ m, C.transitionKernel t n m ≤ ENNReal.ofReal (mmKer lam mu t n m) := by
    intro m
    rw [ctmc_transitionKernel_eq_minKernel C t n m hn, hrate, hK]
    exact ctmcMinKernel_le_of_backward _ _ (fun t x y => ENNReal.ofReal (mmKer lam mu t x y))
      (fun t ht x y => (mmKer_backward_lintegral lam mu hl hm ht x y).le) t t.coe_nonneg n m
  exact ennreal_eq_of_le_of_tsum_eq_one _ _ hle
    ((source_ctmc_transition_kernel_basic C).2.2.1 t n hn) (mmKer_ofReal_tsum lam mu hl hm t.coe_nonneg n) m

theorem mmKer_ofReal_eq_measure (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) {t : ℝ} (ht : 0 ≤ t)
    (n m : ℕ) :
    ENNReal.ofReal (mmKer lam mu t n m) = (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) {m} := by
  rw [mmKer_eq_measure lam mu hl.le hm ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Poisson mixing of the explicit kernels: `∑_x Poi(λ/μ)(x) P_t(x,y) = Poi(λ/μ)(y)`. -/
theorem poiW_mmKer_hasSum (lam mu : ℝ) (hm : 0 < mu) (t : ℝ) (y : ℕ) :
    HasSum (fun x => poiW (lam / mu) x * mmKer lam mu t x y) (poiW (lam / mu) y) := by
  set ρ := lam / mu
  set p := mmP mu t
  set r := mmR lam mu t
  have hterm : ∀ q ∈ antidiagonal y, HasSum (fun x => poiW ρ x * (mmBinW x p q.1 * poiW r q.2))
      (poiW (ρ * p) q.1 * poiW r q.2) := by
    intro q _
    have h := (thin_hasSum ρ p q.1).mul_right (poiW r q.2)
    convert h using 1
    · funext x; simp only [poiW, mmBinW]; ring
    · rfl
  have h := hasSum_sum hterm
  have hρ : ρ * p + r = ρ := by
    simp only [ρ, p, r, mmP, mmR]; field_simp; ring
  rw [poiW_conv, hρ] at h
  convert h using 1
  funext x
  rw [mmKer_eq_mmG, mmG, Finset.mul_sum]

/-- The transition function of the actual chain, as a measure: `P_t(n,·) = Loi(X_t | X_0 = n)`
equals `Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)` for every charged `n`. -/
theorem immigrationDeath_ctmc_cond_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu) (t : ℝ≥0) (n : ℕ)
    (hn : C.chain.initialLaw n ≠ 0) :
    (C.chain.measure[|{ω | C.path ω 0 = n}]).map (fun ω => C.path ω t) =
      Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t) := by
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply (C.path_measurable t) (measurableSet_singleton m)]
  have h := immigrationDeath_transitionKernel_eq_mmKer lam mu hl hm C hrate hK t n hn m
  rw [mmKer_ofReal_eq_measure lam mu hl hm t.coe_nonneg] at h
  rw [← h]
  rfl

/-- **ch-poisson.tex 2169–2178** (`P_t(n,·) = Loi(X_t | X_0 = n) = Bin(n,e^{-μt}) *
Poi(λ(1-e^{-μt})/μ) → Poi(λ/μ)`), for the actual continuous-time chain `X = C.path` of the
jump construction with rates `λ(n) = λ + nμ` and kernel
`P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}` (lines 2146–2149), `λ, μ > 0`: for every
`t ≥ 0` and every state `n` charged by the initial law,
* `P_t(n,m) = ℙ(X_t = m | X_0 = n) = (Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ))({m})` for all `m`;
* as measures, `Loi(X_t | X_0 = n) = Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`, with the
  parameters displayed explicitly;
* `P_t(n,m) → Poi(λ/μ)({m})` as `t → ∞`, for every `m`. -/
theorem source_immigrationDeath_ctmc_transition (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu) (n : ℕ)
    (hn : C.chain.initialLaw n ≠ 0) :
    (∀ (t : ℝ≥0) m, C.transitionKernel t n m =
      (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) {m}) ∧
    (∀ t : ℝ≥0, (C.chain.measure[|{ω | C.path ω 0 = n}]).map (fun ω => C.path ω t) =
      Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) ∧
    (∀ t : ℝ≥0, (mmSurvProb mu t : ℝ) = exp (-(mu * t)) ∧
      (mmImmRate lam mu t : ℝ) = lam * (1 - exp (-(mu * t))) / mu) ∧
    (∀ m, Tendsto (fun t : ℝ≥0 => C.transitionKernel t n m) atTop
      (𝓝 (Po(Real.toNNReal (lam / mu)) {m}))) := by
  have hP : ∀ (t : ℝ≥0) m, C.transitionKernel t n m =
      (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)) {m} := fun t m => by
    rw [immigrationDeath_transitionKernel_eq_mmKer lam mu hl hm C hrate hK t n hn m,
      mmKer_ofReal_eq_measure lam mu hl hm t.coe_nonneg]
  refine ⟨hP, fun t => immigrationDeath_ctmc_cond_law lam mu hl hm C hrate hK t n hn,
    fun t => ⟨mmSurvProb_val mu t (mul_nonneg hm.le t.coe_nonneg), mmImmRate_coe lam mu t hl.le hm t.coe_nonneg⟩,
    fun m => ?_⟩
  have h := (binomial_conv_poisson_tendsto lam mu hl hm n m).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id]
  exact (hP t m).symm

/-- **ch-poisson.tex 2171–2173** (`P_t(n,·) = Loi(X_t | X_0 = n)` with `X` the atom
process): for the actual atom model `M` of lines 2123–2127 (on any probability space) and
the actual chain `C` with the same `λ, μ`, at every state `n` charged by both initial laws,
`Loi(X^{atoms}_t | X^{atoms}_0 = n) = Loi(X^{chain}_t | X^{chain}_0 = n) = P_t(n,·)`, both equal
to `Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`. -/
theorem source_immigrationDeath_ctmc_eq_atom_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    (M : SourceMMInfModel P lam mu) (t : ℝ≥0) (n : ℕ) (hn : C.chain.initialLaw n ≠ 0)
    (hn' : P {ω | M.X 0 ω = n} ≠ 0) :
    (P[|{ω | M.X 0 ω = n}]).map (M.X t) =
      (C.chain.measure[|{ω | C.path ω 0 = n}]).map (fun ω => C.path ω t) ∧
    (∀ m, (P[|{ω | M.X 0 ω = n}]).map (M.X t) {m} = C.transitionKernel t n m) := by
  have h1 := (source_immigrationDeath_transition_law M hl hm t t.coe_nonneg n hn').1
  have h2 := immigrationDeath_ctmc_cond_law lam mu hl hm C hrate hK t n hn
  refine ⟨h1.trans h2.symm, fun m => ?_⟩
  rw [h1, (source_immigrationDeath_ctmc_transition lam mu hl hm C hrate hK n hn).1 t m]

/-- **ch-poisson.tex 2181–2186** («`Poi(λ/μ)` est invariante pour `Q`. Ainsi, si
`X_0 ∼ Poi(λ/μ)`, alors `X_t ∼ Poi(λ/μ)`»), for the actual chain: `Poi(λ/μ)` is invariant
for `Q` (`∑_n Poi(λ/μ)(n) Q(n,m) = 0`); if the initial law is `Poi(λ/μ)` then
`X_t ∼ Poi(λ/μ)` for every `t ≥ 0`; and for every charged `n`, the actual `P_t(n,·)`
converges weightwise to `Poi(λ/μ)` as `t → ∞`. -/
theorem source_immigrationDeath_ctmc_equilibrium (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceCtmcOriginalConstruction Ω ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu) :
    (∀ m, HasSum (fun n : ℕ => (Po(Real.toNNReal (lam / mu))).real {n} *
      immigrationDeathGenerator lam mu n m) 0) ∧
    ((∀ x, C.chain.initialLaw x = Po(Real.toNNReal (lam / mu)) {x}) →
      ∀ t : ℝ≥0, C.chain.measure.map (fun ω => C.path ω t) = Po(Real.toNNReal (lam / mu))) ∧
    (∀ n, C.chain.initialLaw n ≠ 0 → ∀ m, Tendsto (fun t : ℝ≥0 => C.transitionKernel t n m)
      atTop (𝓝 (Po(Real.toNNReal (lam / mu)) {m}))) := by
  refine ⟨source_immigrationDeath_poisson_invariant_generator lam mu hl hm, fun hν t => ?_,
    fun n hn => (source_immigrationDeath_ctmc_transition lam mu hl hm C hrate hK n hn).2.2.2⟩
  have hρ : (0 : ℝ) ≤ lam / mu := div_nonneg hl.le hm.le
  have hpo : ∀ x, Po(Real.toNNReal (lam / mu)) {x} = ENNReal.ofReal (poiW (lam / mu) x) := by
    intro x
    rw [poissonMeasure_singleton, Real.coe_toNNReal _ hρ]; rfl
  have hpos : ∀ x, C.chain.initialLaw x ≠ 0 := by
    intro x
    rw [hν x, hpo x, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    unfold poiW; positivity
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (C.path_measurable t) (measurableSet_singleton y)]
  have hm1 := (source_ctmc_marginal_formula C t).1 y
  change C.chain.measure {ω | C.path ω t = y} = _
  rw [hm1, hpo y]
  have hnn : ∀ x, 0 ≤ poiW (lam / mu) x * mmKer lam mu t x y := fun x =>
    mul_nonneg (by unfold poiW; positivity) (mmKer_nonneg lam mu hl.le hm t.coe_nonneg x y)
  have hs := poiW_mmKer_hasSum lam mu hm t y
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  refine tsum_congr fun x => ?_
  rw [immigrationDeath_transitionKernel_eq_mmKer lam mu hl hm C hrate hK t x (hpos x) y,
    ENNReal.ofReal_mul (by unfold poiW; positivity), hν x, hpo x]

end ProSto.Poisson
