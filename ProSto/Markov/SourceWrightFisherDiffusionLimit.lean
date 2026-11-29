import ProSto.Markov.SourceWrightFisherErgodicityQ5
import ProSto.Markov.SourceWrightFisherDiffusionScaleQ5

/-! Wright–Fisher mean extinction time, diffusion scale, `ch-markov.tex`
lines 4346–4378 (round FULL2515, stage `markov-wright-fisher-diffusion-t3`).

For the Wright–Fisher chain on `{0,…,d}` (`P(x,·) = Bin(d, x/d)`) with mean
extinction time `m_d(x) = E^x(T)`, we prove
`sup_{x} |m_d(x)/d - m_*(x/d)| → 0`, `m_*(p) = -2(p log p + (1-p) log(1-p))`,
hence `m_d(x_d)/d → m_*(p)` whenever `x_d/d → p`.

Method (comparison / super- and subsolutions for `m = 1 + P m`):
* minimum principle for the kernel (every interior state charges `0`);
* exact binomial moments up to order 4 (`bsum_central`);
* with `H(x) = d m_*(x/d)`, `P H - H = d (E m_*(Y) - m_*(p))`, `Y = Bin(d,p)/d`,
  bounded above by a global third-order Taylor bound (convexity of
  `1/(t(1-t))`) and below by a near/far split (convexity near `p`, chi-square
  far from `p`, fourth moment);
* supersolution `(1+ε) H + 3 min(H, η d)`, subsolution `max(a (H - η d), 0)`.
-/

open Finset Real Set

noncomputable section
namespace ProSto.Markov.WFDiff


/-- Binomial expectation `E g(X)`, `X ~ Bin(N,p)`, as a finite sum. -/
def bsum (N : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ y ∈ range (N+1), (N.choose y : ℝ) * p ^ y * (1 - p) ^ (N - y) * g y

theorem bsum_zero (p : ℝ) (g : ℕ → ℝ) : bsum 0 p g = g 0 := by simp [bsum]

theorem bsum_succ (N : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    bsum (N+1) p g = (1 - p) * bsum N p g + p * bsum N p (fun y => g (y+1)) := by
  unfold bsum
  rw [sum_range_succ' _ (N+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
  have e1 : ∑ i ∈ range (N+1), (N.choose i : ℝ) * p ^ (i+1) * (1-p) ^ (N+1-(i+1)) * g (i+1)
      = p * ∑ y ∈ range (N+1), (N.choose y : ℝ) * p ^ y * (1-p) ^ (N-y) * g (y+1) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]; ring
  have e2 : ∑ i ∈ range (N+1), (N.choose (i+1) : ℝ) * p ^ (i+1) * (1-p) ^ (N+1-(i+1)) * g (i+1)
      + (((N+1).choose 0 : ℕ) : ℝ) * p ^ 0 * (1-p) ^ (N+1-0) * g 0
      = (1-p) * ∑ y ∈ range (N+1), (N.choose y : ℝ) * p ^ y * (1-p) ^ (N-y) * g y := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
      add_zero, sum_range_succ' (fun y => (N.choose y : ℝ) * p ^ y * (1-p) ^ (N-y) * g y), mul_add,
      mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi : i < N := mem_range.mp hi
      rw [Nat.add_sub_add_right, show N - i = (N - (i+1)) + 1 by omega, pow_succ]; ring
    · simp; ring
  rw [e1, ← e2]; ring

theorem bsum_add (N : ℕ) (p : ℝ) (g h : ℕ → ℝ) :
    bsum N p (fun y => g y + h y) = bsum N p g + bsum N p h := by
  simp [bsum, mul_add, sum_add_distrib]

theorem bsum_smul (N : ℕ) (p c : ℝ) (g : ℕ → ℝ) :
    bsum N p (fun y => c * g y) = c * bsum N p g := by
  simp only [bsum, mul_sum]; refine sum_congr rfl fun _ _ => by ring

theorem bsum_const (N : ℕ) (p c : ℝ) : bsum N p (fun _ => c) = c := by
  induction N with
  | zero => simp [bsum]
  | succ n ih => rw [bsum_succ, ih]; ring

theorem bsum_mono (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g h : ℕ → ℝ}
    (hgh : ∀ y ≤ N, g y ≤ h y) : bsum N p g ≤ bsum N p h := by
  unfold bsum
  refine sum_le_sum fun y hy => ?_
  have : y ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hy)
  have : 0 ≤ (N.choose y : ℝ) * p ^ y * (1 - p) ^ (N - y) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (hgh y ‹_›) this

/-- Polynomial of degree `≤ 4` in `y`. -/
theorem bsum_poly (N : ℕ) (p a0 a1 a2 a3 a4 : ℝ) :
    bsum N p (fun y => a0 + a1 * y + a2 * (y:ℝ)^2 + a3 * (y:ℝ)^3 + a4 * (y:ℝ)^4) =
      a0 + a1 * bsum N p (fun y => (y:ℝ)) + a2 * bsum N p (fun y => (y:ℝ)^2) +
      a3 * bsum N p (fun y => (y:ℝ)^3) + a4 * bsum N p (fun y => (y:ℝ)^4) := by
  rw [bsum_add, bsum_add, bsum_add, bsum_add, bsum_const, bsum_smul, bsum_smul, bsum_smul,
    bsum_smul]

theorem bsum_m1 (N : ℕ) (p : ℝ) : bsum N p (fun y => (y:ℝ)) = N * p := by
  induction N with
  | zero => simp [bsum]
  | succ n ih =>
    rw [bsum_succ, ih]; push_cast
    rw [bsum_add, ih, bsum_const]; ring

theorem bsum_m2 (N : ℕ) (p : ℝ) : bsum N p (fun y => (y:ℝ)^2) = N * p * (1 - p) + N^2 * p^2 := by
  induction N with
  | zero => simp [bsum]
  | succ n ih =>
    rw [bsum_succ, ih]; push_cast
    have : bsum n p (fun y => ((y:ℝ) + 1)^2) = bsum n p (fun y => (y:ℝ)^2) +
        2 * bsum n p (fun y => (y:ℝ)) + 1 := by
      have e : (fun y : ℕ => ((y:ℝ) + 1)^2) = fun y : ℕ => 1 + 2 * (y:ℝ) + 1 * (y:ℝ)^2 +
          0 * (y:ℝ)^3 + 0 * (y:ℝ)^4 := by funext y; ring
      rw [e, bsum_poly]; ring
    rw [this, ih, bsum_m1]; ring

theorem bsum_m3 (N : ℕ) (p : ℝ) : bsum N p (fun y => (y:ℝ)^3) =
    N*(N-1)*(N-2)*p^3 + 3*(N*(N-1)*p^2) + N*p := by
  induction N with
  | zero => simp [bsum]
  | succ n ih =>
    rw [bsum_succ, ih]; push_cast
    have : bsum n p (fun y => ((y:ℝ) + 1)^3) = bsum n p (fun y => (y:ℝ)^3) +
        3 * bsum n p (fun y => (y:ℝ)^2) + 3 * bsum n p (fun y => (y:ℝ)) + 1 := by
      have e : (fun y : ℕ => ((y:ℝ) + 1)^3) = fun y : ℕ => 1 + 3 * (y:ℝ) + 3 * (y:ℝ)^2 +
          1 * (y:ℝ)^3 + 0 * (y:ℝ)^4 := by funext y; ring
      rw [e, bsum_poly]; ring
    rw [this, ih, bsum_m2, bsum_m1]; ring

theorem bsum_m4 (N : ℕ) (p : ℝ) : bsum N p (fun y => (y:ℝ)^4) =
    N*(N-1)*(N-2)*(N-3)*p^4 + 6*(N*(N-1)*(N-2)*p^3) + 7*(N*(N-1)*p^2) + N*p := by
  induction N with
  | zero => simp [bsum]
  | succ n ih =>
    rw [bsum_succ, ih]; push_cast
    have : bsum n p (fun y => ((y:ℝ) + 1)^4) = bsum n p (fun y => (y:ℝ)^4) +
        4 * bsum n p (fun y => (y:ℝ)^3) + 6 * bsum n p (fun y => (y:ℝ)^2) +
        4 * bsum n p (fun y => (y:ℝ)) + 1 := by
      have e : (fun y : ℕ => ((y:ℝ) + 1)^4) = fun y : ℕ => 1 + 4 * (y:ℝ) + 6 * (y:ℝ)^2 +
          4 * (y:ℝ)^3 + 1 * (y:ℝ)^4 := by funext y; ring
      rw [e, bsum_poly]; ring
    rw [this, ih, bsum_m3, bsum_m2, bsum_m1]; ring

/-- Central moments of `Y = X/N`. -/
theorem bsum_central (N : ℕ) (hN : (N:ℝ) ≠ 0) (p c1 c2 c3 c4 : ℝ) :
    bsum N p (fun y => c1 * ((y:ℝ)/N - p) + c2 * ((y:ℝ)/N - p)^2 + c3 * ((y:ℝ)/N - p)^3 +
      c4 * ((y:ℝ)/N - p)^4) =
      c2 * (p * (1-p) / N) + c3 * (p * (1-p) * (1 - 2*p) / N^2) +
      c4 * (p * (1-p) * (1 + 3 * (N - 2) * p * (1-p)) / N^3) := by
  have e : (fun y : ℕ => c1 * ((y:ℝ)/N - p) + c2 * ((y:ℝ)/N - p)^2 + c3 * ((y:ℝ)/N - p)^3 +
      c4 * ((y:ℝ)/N - p)^4) = fun y : ℕ => (-c1*p + c2*p^2 - c3*p^3 + c4*p^4) +
        (c1/N - 2*c2*p/N + 3*c3*p^2/N - 4*c4*p^3/N) * y +
        (c2/N^2 - 3*c3*p/N^2 + 6*c4*p^2/N^2) * (y:ℝ)^2 +
        (c3/N^3 - 4*c4*p/N^3) * (y:ℝ)^3 + (c4/N^4) * (y:ℝ)^4 := by
    funext y; field_simp; ring
  rw [e, bsum_poly, bsum_m1, bsum_m2, bsum_m3, bsum_m4]
  field_simp; ring



local notation "mStar" => ProSto.Markov.wrightFisherDiffusionTime

/-- Convexity lemma: `φ` continuous on `[a,b]`, `φ'' ≥ 0` on `(a,b)`, `φ(p) = φ'(p) = 0`
for some `p ∈ (a,b)` imply `φ ≥ 0` on `[a,b]`. -/
theorem nonneg_of_second_deriv {a b p : ℝ} {φ φ' φ'' : ℝ → ℝ} (hp : p ∈ Ioo a b)
    (hc : ContinuousOn φ (Icc a b)) (h1 : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Ioo a b, HasDerivAt φ' (φ'' t) t) (h2n : ∀ t ∈ Ioo a b, 0 ≤ φ'' t)
    (hp0 : φ p = 0) (hp1 : φ' p = 0) : ∀ y ∈ Icc a b, 0 ≤ φ y := by
  have hmono : MonotoneOn φ' (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ'') (convex_Ioo a b)
      (fun t ht => (h2 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioo] at ht; exact (h2 t ht).hasDerivWithinAt
    · rw [interior_Ioo] at ht; exact h2n t ht
  intro y hy
  rcases le_total p y with hpy | hyp
  · have hm : MonotoneOn φ (Icc p b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc p b)
        (hc.mono (Icc_subset_Icc hp.1.le le_rfl)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht; exact (h1 t ⟨hp.1.trans ht.1, ht.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at ht
        rw [← hp1]; exact hmono hp ⟨hp.1.trans ht.1, ht.2⟩ ht.1.le
    rw [← hp0]; exact hm ⟨le_rfl, hp.2.le⟩ ⟨hpy, hy.2⟩ hpy
  · have hm : AntitoneOn φ (Icc a p) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Icc a p)
        (hc.mono (Icc_subset_Icc le_rfl hp.2.le)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht; exact (h1 t ⟨ht.1, ht.2.trans hp.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at ht
        rw [← hp1]; exact hmono ⟨ht.1, ht.2.trans hp.2⟩ hp ht.2.le
    rw [← hp0]; exact hm ⟨hy.1, hyp⟩ ⟨hp.1.le, le_rfl⟩ hyp

/-- `m_*'(p)`. -/
def mStarD (p : ℝ) : ℝ := -2 * (log p - log (1 - p))

theorem mStar_cont : ContinuousOn mStar (Icc 0 1) :=
  ProSto.Markov.wrightFisherDiffusionTime_continuous.continuousOn

/-- Upper Taylor bound (used for supersolutions). -/
theorem mStar_upper {p y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    mStar y ≤ mStar p + mStarD p * (y - p) - (y - p)^2 / (p * (1-p)) -
      (2*p - 1) * (y - p)^3 / (3 * (p * (1-p))^2) := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hb : 0 < p * (1-p) := mul_pos hp.1 hq
  set b := p * (1-p)
  let φ := fun t => mStar p + mStarD p * (t - p) - (t - p)^2 / b -
      (2*p - 1) * (t - p)^3 / (3 * b^2) - mStar t
  let φ' := fun t => mStarD p - 2 * (t - p) / b - (2*p - 1) * (t - p)^2 / b^2 -
      (-2 * (log t - log (1 - t)))
  let φ'' := fun t => - 2 / b - 2 * (2*p - 1) * (t - p) / b^2 - (-2 * (1 / t + 1 / (1 - t)))
  have key := nonneg_of_second_deriv (φ := φ) (φ' := φ') (φ'' := φ'') hp ?_ ?_ ?_ ?_ ?_ ?_ y hy
  · simp only [φ] at key; linarith
  · exact (by fun_prop : Continuous fun t => mStar p + mStarD p * (t - p) - (t - p)^2 / b -
      (2*p - 1) * (t - p)^3 / (3 * b^2)).continuousOn.sub mStar_cont
  · intro t ht
    have h := ProSto.Markov.wrightFisherDiffusionTime_hasDerivAt ht.1 ht.2
    have hpoly : HasDerivAt (fun t => mStar p + mStarD p * (t - p) - (t - p)^2 / b -
        (2*p - 1) * (t - p)^3 / (3 * b^2))
        (mStarD p - 2 * (t - p) / b - (2*p - 1) * (t - p)^2 / b^2) t := by
      have := ((((hasDerivAt_id t).sub_const p).const_mul (mStarD p)).const_add (mStar p)).sub
        ((((hasDerivAt_id t).sub_const p).pow 2).div_const b) |>.sub
        (((((hasDerivAt_id t).sub_const p).pow 3).const_mul (2*p-1)).div_const (3 * b^2))
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    exact hpoly.sub h
  · intro t ht
    have h := ProSto.Markov.wrightFisherDiffusionTime_hasDerivAt_deriv ht.1 ht.2
    have hpoly : HasDerivAt (fun t => mStarD p - 2 * (t - p) / b - (2*p - 1) * (t - p)^2 / b^2)
        (- 2 / b - 2 * (2*p - 1) * (t - p) / b^2) t := by
      have := ((((hasDerivAt_id t).sub_const p).const_mul 2).div_const b).const_sub (mStarD p) |>.sub
        (((((hasDerivAt_id t).sub_const p).pow 2).const_mul (2*p-1)).div_const (b^2))
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    exact hpoly.sub h
  · intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have e : φ'' t = 2 * (t - p)^2 * ((1-p)^2 - (1 - 2*p) * t) / (t * (1-t) * b^2) := by
      have : t ≠ 0 := ht.1.ne'
      have : 1 - t ≠ 0 := ht1.ne'
      have : p ≠ 0 := hp.1.ne'
      have : 1 - p ≠ 0 := hq.ne'
      simp only [φ'', b]; field_simp; ring
    rw [e]
    have : 0 ≤ (1-p)^2 - (1 - 2*p) * t := by
      nlinarith [mul_nonneg (sq_nonneg (1-p)) ht1.le, mul_nonneg (sq_nonneg p) ht.1.le]
    have := ht.1
    positivity
  · simp [φ]
  · simp [φ', mStarD]


theorem mul_log_sub_le {y p : ℝ} (hy : 0 ≤ y) (hp : 0 < p) :
    y * (log y - log p) ≤ y * (y / p - 1) := by
  rcases hy.lt_or_eq with hy | hy
  · rw [← log_div hy.ne' hp.ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hp)) hy.le
  · subst hy; simp

/-- Chi-square bound: `2 D(y‖p) ≤ 2 (y-p)^2/(p(1-p))`. -/
theorem mStar_chi2 {p y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    mStar p + mStarD p * (y - p) - 2 * (y - p)^2 / (p * (1-p)) ≤ mStar y := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  have h1 := mul_log_sub_le hy.1 hp.1
  have h2 := mul_log_sub_le (sub_nonneg.mpr hy.2) hq
  have e : mStar p + mStarD p * (y - p) - mStar y =
      2 * (y * (log y - log p) + (1 - y) * (log (1 - y) - log (1 - p))) := by
    simp only [ProSto.Markov.wrightFisherDiffusionTime, mStarD]; ring
  have e2 : y * (y / p - 1) + (1 - y) * ((1 - y) / (1 - p) - 1) = (y - p)^2 / (p * (1 - p)) := by
    have : p ≠ 0 := hp.1.ne'
    have : 1 - p ≠ 0 := hq.ne'
    field_simp; ring
  rw [show 2 * (y-p)^2 / (p*(1-p)) = 2 * ((y-p)^2 / (p*(1-p))) by ring, ← e2]
  linarith

/-- Near bound by convexity. -/
theorem mStar_near {p r η : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hsub : Icc (p - r) (p + r) ⊆ Ioo 0 1)
    (hcmp : ∀ t ∈ Icc (p - r) (p + r), p * (1 - p) ≤ (1 + η) * (t * (1 - t))) :
    ∀ y ∈ Icc (p - r) (p + r),
      mStar p + mStarD p * (y - p) - (1 + η) * (y - p)^2 / (p * (1-p)) ≤ mStar y := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hb : 0 < p * (1-p) := mul_pos hp.1 hq
  set b := p * (1-p)
  let φ := fun t => mStar t - (mStar p + mStarD p * (t - p) - (1 + η) * (t - p)^2 / b)
  let φ' := fun t => -2 * (log t - log (1 - t)) - (mStarD p - (1 + η) * (2 * (t - p)) / b)
  let φ'' := fun t => -2 * (1 / t + 1 / (1 - t)) - (- (1 + η) * 2 / b)
  have hpI : p ∈ Ioo (p - r) (p + r) := ⟨by linarith, by linarith⟩
  intro y hy
  have key := nonneg_of_second_deriv (φ := φ) (φ' := φ') (φ'' := φ'') hpI ?_ ?_ ?_ ?_ ?_ ?_ y hy
  · simp only [φ] at key; linarith
  · exact (mStar_cont.mono (hsub.trans Ioo_subset_Icc_self)).sub
      (by fun_prop : Continuous fun t =>
        mStar p + mStarD p * (t - p) - (1 + η) * (t - p)^2 / b).continuousOn
  · intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have h := ProSto.Markov.wrightFisherDiffusionTime_hasDerivAt ht'.1 ht'.2
    have hpoly : HasDerivAt (fun t => mStar p + mStarD p * (t - p) - (1 + η) * (t - p)^2 / b)
        (mStarD p - (1 + η) * (2 * (t - p)) / b) t := by
      have := ((((hasDerivAt_id t).sub_const p).const_mul (mStarD p)).const_add (mStar p)).sub
        (((((hasDerivAt_id t).sub_const p).pow 2).const_mul (1 + η)).div_const b)
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    exact h.sub hpoly
  · intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have h := ProSto.Markov.wrightFisherDiffusionTime_hasDerivAt_deriv ht'.1 ht'.2
    have hpoly : HasDerivAt (fun t => mStarD p - (1 + η) * (2 * (t - p)) / b)
        (- (1 + η) * 2 / b) t := by
      have := (((((hasDerivAt_id t).sub_const p).const_mul 2).const_mul (1 + η)).div_const b).const_sub
        (mStarD p)
      refine this.congr_deriv ?_
      ring
    exact h.sub hpoly
  · intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have ht1 : 0 < 1 - t := by linarith [ht'.2]
    have htt : 0 < t * (1 - t) := mul_pos ht'.1 ht1
    have hc := hcmp t (Ioo_subset_Icc_self ht)
    have e : φ'' t = 2 * ((1 + η) * (t * (1 - t)) - b) / (b * (t * (1 - t))) := by
      have : t ≠ 0 := ht'.1.ne'
      have : 1 - t ≠ 0 := ht1.ne'
      simp only [φ'']; field_simp; ring
    rw [e]
    have : 0 ≤ (1 + η) * (t * (1 - t)) - b := by linarith
    positivity
  · simp [φ]
  · simp [φ', mStarD]

/-- Combined lower bound, valid for all `y ∈ [0,1]` when `p ∈ [δ, 1-δ]`. -/
theorem mStar_lower {p y δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hη : 0 < η) (hη1 : η ≤ 1)
    (hp : p ∈ Icc δ (1 - δ)) (hy : y ∈ Icc (0:ℝ) 1) :
    mStar p + mStarD p * (y - p) - (1 + η) * (y - p)^2 / (p * (1-p)) -
      2 * (y - p)^4 / ((η * δ / 4)^2 * (p * (1-p))) ≤ mStar y := by
  set r := η * δ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hq : 0 < 1 - p := by linarith [hp'.2]
  have hb : 0 < p * (1-p) := mul_pos hp'.1 hq
  have hbδ : δ / 2 ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
  have h4 : 0 ≤ 2 * (y - p)^4 / (r^2 * (p * (1-p))) := by positivity
  have hq2 : 0 ≤ (1 + η) * (y - p)^2 / (p * (1-p)) := by positivity
  rcases le_or_gt |y - p| r with hyp | hyp
  · have hy' : y ∈ Icc (p - r) (p + r) := ⟨by linarith [(abs_le.mp hyp).1],
      by linarith [(abs_le.mp hyp).2]⟩
    have hsub : Icc (p - r) (p + r) ⊆ Ioo 0 1 := by
      intro t ht
      have : r ≤ δ / 4 := by rw [hr]; nlinarith
      exact ⟨by linarith [ht.1, hp.1], by linarith [ht.2, hp.2]⟩
    have hcmp : ∀ t ∈ Icc (p - r) (p + r), p * (1 - p) ≤ (1 + η) * (t * (1 - t)) := by
      intro t ht
      have ht' := hsub ht
      have habs : |t - p| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have e : t * (1 - t) - p * (1 - p) = (t - p) * (1 - t - p) := by ring
      have h1 : |(t - p) * (1 - t - p)| ≤ r := by
        rw [abs_mul]
        have : |1 - t - p| ≤ 1 := abs_le.mpr ⟨by linarith [ht'.2, hp'.2], by linarith [ht'.1, hp'.1]⟩
        nlinarith [abs_nonneg (t - p), abs_nonneg (1 - t - p)]
      have h2 : p * (1 - p) - r ≤ t * (1 - t) := by
        have := (abs_le.mp h1).1; linarith
      have h3 : (1 + η) * r ≤ η * (p * (1 - p)) := by
        rw [hr]; nlinarith
      nlinarith
    have := mStar_near hp' hr0 hsub hcmp y hy'
    linarith
  · have hc := mStar_chi2 hp' hy
    have hr2 : r^2 ≤ (y - p)^2 := by
      rw [← sq_abs (y - p)]; exact pow_le_pow_left₀ hr0.le hyp.le 2
    have : 2 * (y - p)^2 / (p * (1-p)) ≤
        (1 + η) * (y - p)^2 / (p * (1-p)) + 2 * (y - p)^4 / (r^2 * (p * (1-p))) := by
      have e : 2 * (y - p)^4 / (r^2 * (p * (1-p))) = 2 * (y - p)^2 / (p * (1-p)) *
          ((y - p)^2 / r^2) := by field_simp
      have : 1 ≤ (y - p)^2 / r^2 := by rw [le_div_iff₀ (by positivity)]; linarith
      have h0 : 0 ≤ 2 * (y - p)^2 / (p * (1-p)) := by positivity
      rw [e]; nlinarith
    linarith


theorem neg_mul_log_le_one_sub {t : ℝ} (ht : 0 ≤ t) : -(t * log t) ≤ 1 - t := by
  rcases ht.lt_or_eq with ht | ht
  · have := log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [log_inv] at this
    have h2 : t * (-log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left this ht.le
    rw [mul_sub, mul_inv_cancel₀ ht.ne'] at h2; linarith
  · subst ht; simp

theorem mStar_le_two {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : mStar p ≤ 2 := by
  have h1 := neg_mul_log_le_one_sub hp.1
  have h2 := neg_mul_log_le_one_sub (sub_nonneg.mpr hp.2)
  simp only [ProSto.Markov.wrightFisherDiffusionTime]; linarith

theorem mStar_nonneg {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ mStar p :=
  ProSto.Markov.source_wrightFisher_diffusion_boundary_problem.2.2.2.1 p hp

theorem mStar_symm (p : ℝ) : mStar (1 - p) = mStar p := by
  simp only [ProSto.Markov.wrightFisherDiffusionTime, sub_sub_cancel]; ring

theorem mStar_le_sqrt {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : mStar p ≤ 6 * √p := by
  have hs : 0 ≤ √p := sqrt_nonneg p
  have hps : p ≤ √p := by
    have : √p ≤ 1 := sqrt_le_one.mpr hp.2
    have := sq_sqrt hp.1
    nlinarith
  -- `-p log p ≤ 2 √p`
  have hA : -(p * log p) ≤ 2 * √p := by
    rcases hp.1.lt_or_eq with hp0 | hp0
    · have hs0 : 0 < √p := sqrt_pos.mpr hp0
      have hl : log p = 2 * log √p := by
        rw [log_sqrt hp.1]; ring
      have := log_le_sub_one_of_pos (inv_pos.mpr hs0)
      rw [log_inv] at this
      have : -(p * log p) ≤ 2 * p * ((√p)⁻¹ - 1) := by
        rw [hl]; nlinarith
      have e : 2 * p * ((√p)⁻¹ - 1) = 2 * √p - 2 * p := by
        rw [mul_sub, mul_one, mul_assoc, ← div_eq_mul_inv, div_sqrt]
      linarith
    · subst hp0; simp
  -- `-(1-p) log (1-p) ≤ p`
  have hB : -((1 - p) * log (1 - p)) ≤ p := by
    rcases (sub_nonneg.mpr hp.2).lt_or_eq with hq | hq
    · have := log_le_sub_one_of_pos (inv_pos.mpr hq)
      rw [log_inv] at this
      have h2 : (1 - p) * (-log (1 - p)) ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left this hq.le
      rw [mul_sub, mul_inv_cancel₀ hq.ne'] at h2; linarith
    · rw [← hq]; simp; linarith [hp.1]
  simp only [ProSto.Markov.wrightFisherDiffusionTime]; linarith

/-- `m_*(p) > c > 0` forces `p ∈ [c²/36, 1 - c²/36]`. -/
theorem mStar_gt_mem {p c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 < c) (h : c < mStar p) :
    p ∈ Set.Icc (c^2/36) (1 - c^2/36) := by
  have h1 := mStar_le_sqrt hp
  have h2 := mStar_le_sqrt (p := 1 - p) ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  rw [mStar_symm] at h2
  constructor
  · have : c < 6 * √p := lt_of_lt_of_le h h1
    have : c^2 < (6 * √p)^2 := by nlinarith
    rw [mul_pow, sq_sqrt hp.1] at this; linarith
  · have : c < 6 * √(1-p) := lt_of_lt_of_le h h2
    have : c^2 < (6 * √(1-p))^2 := by nlinarith
    rw [mul_pow, sq_sqrt (sub_nonneg.mpr hp.2)] at this; linarith

/-- The Taylor polynomial sum. -/
theorem bsum_taylor (N : ℕ) (hN : (N:ℝ) ≠ 0) (p c0 c1 c2 c3 c4 : ℝ) :
    bsum N p (fun y => (N:ℝ) * (c0 + c1 * ((y:ℝ)/N - p) + c2 * ((y:ℝ)/N - p)^2 +
      c3 * ((y:ℝ)/N - p)^3 + c4 * ((y:ℝ)/N - p)^4)) =
      N * (c0 + (c2 * (p * (1-p) / N) + c3 * (p * (1-p) * (1 - 2*p) / N^2) +
      c4 * (p * (1-p) * (1 + 3 * (N - 2) * p * (1-p)) / N^3))) := by
  rw [bsum_smul]
  have e : (fun y : ℕ => c0 + c1 * ((y:ℝ)/N - p) + c2 * ((y:ℝ)/N - p)^2 +
      c3 * ((y:ℝ)/N - p)^3 + c4 * ((y:ℝ)/N - p)^4) = fun y : ℕ => c0 + (c1 * ((y:ℝ)/N - p) +
      c2 * ((y:ℝ)/N - p)^2 + c3 * ((y:ℝ)/N - p)^3 + c4 * ((y:ℝ)/N - p)^4) := by
    funext y; ring
  rw [e, bsum_add, bsum_const, bsum_central N hN]

theorem div_mem_unit {N : ℕ} (hN : 0 < N) {y : ℕ} (hy : y ≤ N) : (y:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hy⟩

/-- Generator of `H = N m_*(·/N)`, upper bound. -/
theorem gen_upper {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    bsum N p (fun y => (N:ℝ) * mStar ((y:ℝ)/N)) - N * mStar p ≤
      -1 + (1 - 2*p)^2 / (3 * N * (p * (1-p))) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hb : 0 < p * (1-p) := mul_pos hp.1 hq
  have hmono := bsum_mono N hp.1.le hp.2.le (g := fun y => (N:ℝ) * mStar ((y:ℝ)/N))
    (h := fun y => (N:ℝ) * (mStar p + mStarD p * ((y:ℝ)/N - p) + (-1 / (p * (1-p))) * ((y:ℝ)/N - p)^2
      + (-(2*p - 1) / (3 * (p * (1-p))^2)) * ((y:ℝ)/N - p)^3 + 0 * ((y:ℝ)/N - p)^4)) (by
      intro y hy
      have := mStar_upper hp (div_mem_unit hN hy)
      apply mul_le_mul_of_nonneg_left _ hNp.le
      have e1 : (-1 / (p * (1-p))) * ((y:ℝ)/N - p)^2 = -(((y:ℝ)/N - p)^2 / (p * (1-p))) := by ring
      have e2 : (-(2*p - 1) / (3 * (p * (1-p))^2)) * ((y:ℝ)/N - p)^3 =
        -((2*p - 1) * ((y:ℝ)/N - p)^3 / (3 * (p * (1-p))^2)) := by ring
      rw [e1, e2]; linarith)
  rw [bsum_taylor N hN'] at hmono
  have e : (N:ℝ) * (mStar p + ((-1 / (p * (1-p))) * (p * (1-p) / N) +
      (-(2*p - 1) / (3 * (p * (1-p))^2)) * (p * (1-p) * (1 - 2*p) / N^2) +
      0 * (p * (1-p) * (1 + 3 * (N - 2) * p * (1-p)) / N^3))) =
      N * mStar p + (-1 + (1 - 2*p)^2 / (3 * N * (p * (1-p)))) := by
    have := hp.1.ne'; have := hq.ne'
    field_simp; ring
  linarith

/-- Generator of `H`, lower bound on `[δ, 1-δ]`. -/
theorem gen_lower {N : ℕ} (hN : 0 < N) {p δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hη : 0 < η)
    (hη1 : η ≤ 1) (hp : p ∈ Icc δ (1 - δ)) :
    -(1 + η) - 4 / ((η * δ / 4)^2 * N) ≤
      bsum N p (fun y => (N:ℝ) * mStar ((y:ℝ)/N)) - N * mStar p := by
  set r := η * δ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hq : 0 < 1 - p := by linarith [hp'.2]
  have hb : 0 < p * (1-p) := mul_pos hp'.1 hq
  have hb4 : p * (1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
  have hmono := bsum_mono N hp'.1.le hp'.2.le (h := fun y => (N:ℝ) * mStar ((y:ℝ)/N))
    (g := fun y => (N:ℝ) * (mStar p + mStarD p * ((y:ℝ)/N - p) + (-(1 + η) / (p * (1-p))) *
      ((y:ℝ)/N - p)^2 + 0 * ((y:ℝ)/N - p)^3 + (-2 / (r^2 * (p * (1-p)))) * ((y:ℝ)/N - p)^4)) (by
      intro y hy
      have := mStar_lower hδ hδ2 hη hη1 hp (div_mem_unit hN hy)
      apply mul_le_mul_of_nonneg_left _ hNp.le
      have e1 : (-(1 + η) / (p * (1-p))) * ((y:ℝ)/N - p)^2 =
        -((1 + η) * ((y:ℝ)/N - p)^2 / (p * (1-p))) := by ring
      have e2 : (-2 / (r^2 * (p * (1-p)))) * ((y:ℝ)/N - p)^4 =
        -(2 * ((y:ℝ)/N - p)^4 / (r^2 * (p * (1-p)))) := by ring
      rw [e1, e2]; linarith)
  rw [bsum_taylor N hN'] at hmono
  have e : (N:ℝ) * (mStar p + ((-(1 + η) / (p * (1-p))) * (p * (1-p) / N) +
      0 * (p * (1-p) * (1 - 2*p) / N^2) +
      (-2 / (r^2 * (p * (1-p)))) * (p * (1-p) * (1 + 3 * (N - 2) * p * (1-p)) / N^3))) =
      N * mStar p - (1 + η) - 2 * (1 + 3 * (N - 2) * (p * (1-p))) / (r^2 * N^2) := by
    have := hp'.1.ne'; have := hq.ne'; have := hr0.ne'
    field_simp; ring
  have hk : 2 * (1 + 3 * (N - 2) * (p * (1-p))) / (r^2 * N^2) ≤ 4 / (r^2 * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 + 3 * (N - 2) * (p * (1-p)) ≤ 2 * N := by nlinarith
    have : 0 < r^2 * N := by positivity
    nlinarith
  linarith

/-- Generator of `H`, global chi-square lower bound `L H ≥ -2`. -/
theorem gen_chi2 {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    -2 ≤ bsum N p (fun y => (N:ℝ) * mStar ((y:ℝ)/N)) - N * mStar p := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hmono := bsum_mono N hp.1.le hp.2.le (h := fun y => (N:ℝ) * mStar ((y:ℝ)/N))
    (g := fun y => (N:ℝ) * (mStar p + mStarD p * ((y:ℝ)/N - p) + (-2 / (p * (1-p))) *
      ((y:ℝ)/N - p)^2 + 0 * ((y:ℝ)/N - p)^3 + 0 * ((y:ℝ)/N - p)^4)) (by
      intro y hy
      have := mStar_chi2 hp (div_mem_unit hN hy)
      apply mul_le_mul_of_nonneg_left _ hNp.le
      have e1 : (-2 / (p * (1-p))) * ((y:ℝ)/N - p)^2 = -(2 * ((y:ℝ)/N - p)^2 / (p * (1-p))) := by
        ring
      rw [e1]; linarith)
  rw [bsum_taylor N hN'] at hmono
  have e : (N:ℝ) * (mStar p + ((-2 / (p * (1-p))) * (p * (1-p) / N) +
      0 * (p * (1-p) * (1 - 2*p) / N^2) +
      0 * (p * (1-p) * (1 + 3 * (N - 2) * p * (1-p)) / N^3))) = N * mStar p - 2 := by
    have := hp.1.ne'; have := hq.ne'
    field_simp; ring
  linarith

section Chain
variable {N : ℕ} [NeZero N]

theorem kernel_sum_eq_bsum (x : Fin (N+1)) (g : ℕ → ℝ) :
    ∑ y : Fin (N+1), (wrightFisherKernel N x y).toReal * g y.val = bsum N ((x.val:ℝ)/N) g := by
  simp_rw [(source_wright_fisher_matrix x _).2]
  rw [Fin.sum_univ_eq_sum_range
    (fun y => (N.choose y : ℝ) * ((x.val:ℝ)/N)^y * (1 - (x.val:ℝ)/N)^(N-y) * g y) (N+1)]
  rfl

theorem kernel_row_sum_real (x : Fin (N+1)) : ∑ y : Fin (N+1), (wrightFisherKernel N x y).toReal = 1 := by
  have := kernel_sum_eq_bsum x (fun _ => 1)
  simp only [mul_one] at this
  rw [this, bsum_const]

theorem kernel_to_zero_pos (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    0 < (wrightFisherKernel N x 0).toReal := by
  rw [(source_wright_fisher_matrix x 0).2]
  have hxN : x.val < N := by
    have h1 : x ≠ Fin.last N := fun h => hx (by simp [h])
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h => h1 (Fin.ext (by simp [h])))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have : (x.val : ℝ) / N < 1 := by rw [div_lt_one hNpos]; exact_mod_cast hxN
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  exact pow_pos (by linarith) N

/-- Minimum principle for the Wright–Fisher kernel: a function that is
nonnegative at `0` and `d` and superharmonic (`P u ≤ u`) at the interior states
is nonnegative. -/
theorem wf_comparison (u : Fin (N+1) → ℝ) (h0 : 0 ≤ u 0) (hN : 0 ≤ u (Fin.last N))
    (hsup : ∀ x ∉ wrightFisherBoundary N, ∑ y, (wrightFisherKernel N x y).toReal * u y ≤ u x) :
    ∀ x, 0 ≤ u x := by
  obtain ⟨z, hz⟩ := Finite.exists_min u
  by_contra hneg
  push Not at hneg
  obtain ⟨w, hw⟩ := hneg
  have hzneg : u z < 0 := lt_of_le_of_lt (hz w) hw
  have hzB : z ∉ wrightFisherBoundary N := by
    intro h
    rcases h with h | h
    · rw [h] at hzneg; linarith
    · simp only [Set.mem_singleton_iff] at h; rw [h] at hzneg; linarith
  have hK0 := kernel_to_zero_pos z hzB
  have hsum : ∑ y, (wrightFisherKernel N z y).toReal * u y =
      u z + ∑ y, (wrightFisherKernel N z y).toReal * (u y - u z) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, kernel_row_sum_real, one_mul]; ring
  have hterm : (wrightFisherKernel N z 0).toReal * (u 0 - u z) ≤
      ∑ y, (wrightFisherKernel N z y).toReal * (u y - u z) :=
    single_le_sum (f := fun y => (wrightFisherKernel N z y).toReal * (u y - u z))
      (fun y _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hz y))) (mem_univ 0)
  have : 0 < (wrightFisherKernel N z 0).toReal * (u 0 - u z) := mul_pos hK0 (by linarith)
  have := hsup z hzB
  linarith

/-- Real mean extinction time. -/
def mR (N : ℕ) [NeZero N] (x : Fin (N+1)) : ℝ := (wrightFisherMeanExtinction N x).toReal

theorem mR_boundary0 : mR N 0 = 0 := by
  simp [mR, (source_wrightFisher_mean_extinction_equation (Ω := Unit) (N := N)).2.1 0 (by simp)]

theorem mR_boundaryN : mR N (Fin.last N) = 0 := by
  simp [mR, (source_wrightFisher_mean_extinction_equation (Ω := Unit) (N := N)).2.1 (Fin.last N)
    (by simp)]

theorem mR_step (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    ∑ y, (wrightFisherKernel N x y).toReal * mR N y = mR N x - 1 := by
  have := (source_wrightFisher_mean_extinction_equation (Ω := Unit) (N := N)).2.2.2.2 x hx
  simp only [mR]; linarith

omit [NeZero N] in
theorem interior_bounds (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    1 ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ N - 1 := by
  have h0 : x ≠ 0 := fun h => hx (by simp [h])
  have h1 : x ≠ Fin.last N := fun h => hx (by simp [h])
  have a : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exact absurd (Fin.ext (by simpa using h)) h0
    · exact h
  have b : x.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
    (fun h => h1 (Fin.ext (by simp [h])))
  refine ⟨by exact_mod_cast a, ?_⟩
  have : x.val + 1 ≤ N := b
  have : ((x.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
  push_cast at this; linarith

theorem interior_p (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    (x.val : ℝ) / N ∈ Set.Ioo (0:ℝ) 1 := by
  have hb := interior_bounds x hx
  have hNp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact ⟨by apply div_pos <;> linarith, by rw [div_lt_one hNp]; linarith⟩

omit [NeZero N] in
theorem interior_Nb (hN2 : (2:ℝ) ≤ N) (x : Fin (N+1)) (hx : x ∉ wrightFisherBoundary N) :
    1/2 ≤ N * ((x.val:ℝ)/N * (1 - (x.val:ℝ)/N)) := by
  have hb := interior_bounds x hx
  have hNp : (0:ℝ) < N := by linarith
  have e : (N:ℝ) * ((x.val:ℝ)/N * (1 - (x.val:ℝ)/N)) = (x.val:ℝ) * (N - x.val) / N := by
    field_simp
  rw [e, le_div_iff₀ hNp]
  nlinarith

/-- Supersolution bound. -/
theorem mR_upper {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hN2 : (2:ℝ) ≤ N)
    (hNb : 2 ≤ (N:ℝ) * (η^2/36) * ε) (x : Fin (N+1)) :
    mR N x ≤ (1 + ε) * (N * mStar ((x.val:ℝ)/N)) + 3 * min (N * mStar ((x.val:ℝ)/N)) (η * N) := by
  have hNp : (0:ℝ) < N := by linarith
  set Hn : ℕ → ℝ := fun y => (N:ℝ) * mStar ((y:ℝ)/N) with hHn
  let g : ℕ → ℝ := fun y => (1 + ε) * Hn y + 3 * min (Hn y) (η * N)
  have hzero : Hn 0 = 0 := by simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have hlast : Hn N = 0 := by
    simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have hKnn : ∀ x y : Fin (N+1), 0 ≤ (wrightFisherKernel N x y).toReal := fun _ _ => ENNReal.toReal_nonneg
  have key := wf_comparison (fun y => g y.val - mR N y) ?_ ?_ ?_ x
  · simp only [g] at key; linarith
  · simp [g, hzero, mR_boundary0, min_eq_left (by positivity : (0:ℝ) ≤ η * N)]
  · simp only [Fin.val_last, g, hlast, mR_boundaryN]
    rw [min_eq_left (by positivity : (0:ℝ) ≤ η * N)]; simp
  · intro z hz
    have hp := interior_p z hz
    set p := (z.val : ℝ) / N with hpdef
    have hHz : Hn z.val = N * mStar p := rfl
    simp only [mul_sub, sum_sub_distrib, mR_step z hz]
    have hsg : ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * g y.val =
        (1 + ε) * bsum N p Hn + 3 * ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal *
          min (Hn y.val) (η * N) := by
      rw [← kernel_sum_eq_bsum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      simp only [g]; ring
    rw [hsg]
    have hA := gen_upper (NeZero.pos N) hp
    have hmin1 : ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * min (Hn y.val) (η * N)
        ≤ bsum N p Hn := by
      rw [← kernel_sum_eq_bsum]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hKnn z y)
    have hmin2 : ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * min (Hn y.val) (η * N)
        ≤ η * N := by
      calc _ ≤ ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * (η * N) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hKnn z y)
        _ = η * N := by rw [← sum_mul, kernel_row_sum_real, one_mul]
    have hpq : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
    have hsq : (1 - 2*p)^2 ≤ 1 := by nlinarith [hp.1, hp.2]
    simp only [g]
    rw [hHz]
    by_cases hc : N * mStar p ≤ η * N
    · rw [min_eq_left hc]
      have hNb' := interior_Nb hN2 z hz
      have : (1 - 2*p)^2 / (3 * N * (p * (1-p))) ≤ 2/3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hA' : bsum N p Hn - N * mStar p ≤ -1/3 := by
        have := hA; simp only [Hn] at this ⊢; linarith
      nlinarith
    · push Not at hc
      rw [min_eq_right hc.le]
      have hm : η < mStar p := by
        by_contra h; push Not at h; have := mul_le_mul_of_nonneg_left h hNp.le; linarith
      have hmem := mStar_gt_mem (Set.Ioo_subset_Icc_self hp) hη hm
      have hδ : η^2/36 / 2 ≤ p * (1 - p) := by
        have : η^2/36 ≤ 1/36 * η^2 := by ring_nf; rfl
        nlinarith [hmem.1, hmem.2, sq_nonneg η]
      have : (1 - 2*p)^2 / (3 * N * (p * (1-p))) ≤ ε / 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hA' : bsum N p Hn - N * mStar p ≤ -1 + ε/3 := by
        have := hA; simp only [Hn] at this ⊢; linarith
      nlinarith

/-- Subsolution bound. -/
theorem mR_lower {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hNb : 4 ≤ (N:ℝ) * (η * (η^2/36) / 4)^2 * η) (x : Fin (N+1)) :
    (1 / (1 + 2*η)) * (N * mStar ((x.val:ℝ)/N) - η * N) ≤ mR N x := by
  have hNp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set a := 1 / (1 + 2*η) with ha
  have ha0 : 0 < a := by positivity
  set Hn : ℕ → ℝ := fun y => (N:ℝ) * mStar ((y:ℝ)/N) with hHn
  let g : ℕ → ℝ := fun y => max (a * (Hn y - η * N)) 0
  have hzero : Hn 0 = 0 := by simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have hlast : Hn N = 0 := by
    simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have hneg : a * (0 - η * N) ≤ 0 := by
    have : 0 ≤ η * N := by positivity
    nlinarith
  have hKnn : ∀ x y : Fin (N+1), 0 ≤ (wrightFisherKernel N x y).toReal := fun _ _ => ENNReal.toReal_nonneg
  have key := wf_comparison (fun y => mR N y - g y.val) ?_ ?_ ?_ x
  · simp only [g] at key
    have := le_max_left (a * (Hn x.val - η * N)) 0
    simp only [Hn] at this; linarith
  · simp [g, hzero, mR_boundary0]; positivity
  · simp only [Fin.val_last, g, hlast, mR_boundaryN, max_eq_right hneg]; simp
  · intro z hz
    have hp := interior_p z hz
    set p := (z.val : ℝ) / N with hpdef
    have hHz : Hn z.val = N * mStar p := rfl
    simp only [mul_sub, sum_sub_distrib, mR_step z hz]
    suffices h : g z.val - 1 ≤ ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * g y.val by
      linarith
    by_cases hc : a * (Hn z.val - η * N) ≤ 0
    · have : g z.val = 0 := max_eq_right hc
      rw [this]
      have : 0 ≤ ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * g y.val :=
        sum_nonneg fun y _ => mul_nonneg (hKnn z y) (le_max_right _ _)
      linarith
    · push Not at hc
      have hgz : g z.val = a * (Hn z.val - η * N) := max_eq_left hc.le
      rw [hgz]
      have hm : η < mStar p := by
        have : η * N < N * mStar p := by
          rw [← hHz]; have := (mul_pos_iff_of_pos_left ha0).mp hc; linarith
        nlinarith
      have hmem := mStar_gt_mem (Set.Ioo_subset_Icc_self hp) hη hm
      have hδ0 : 0 < η^2/36 := by positivity
      have hδ2 : η^2/36 ≤ 1/2 := by nlinarith
      have hL := gen_lower (NeZero.pos N) hδ0 hδ2 hη hη1 hmem
      have h4 : 4 / ((η * (η^2/36) / 4)^2 * N) ≤ η := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hsum : ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * (a * (Hn y.val - η * N))
          = a * (bsum N p Hn - η * N) := by
        rw [show (fun y : Fin (N+1) => (wrightFisherKernel N z y).toReal * (a * (Hn y.val - η * N)))
          = fun y => a * ((wrightFisherKernel N z y).toReal * Hn y.val) -
            (a * (η * N)) * (wrightFisherKernel N z y).toReal by funext y; ring]
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kernel_sum_eq_bsum, kernel_row_sum_real]; ring
      have hge : a * (bsum N p Hn - η * N) ≤
          ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * g y.val := by
        rw [← hsum]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hKnn z y)
      have hL' : bsum N p Hn ≥ Hn z.val - (1 + 2*η) := by
        rw [hHz]; simp only [Hn] at hL ⊢; linarith
      have : a * (1 + 2*η) = 1 := by rw [ha]; field_simp
      nlinarith

/-- `H/2` is a subsolution: `m(x) ≥ d m_*(x/d) / 2` for every `x`. -/
theorem mR_half_lower (x : Fin (N+1)) : (N * mStar ((x.val:ℝ)/N)) / 2 ≤ mR N x := by
  have hNp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set Hn : ℕ → ℝ := fun y => (N:ℝ) * mStar ((y:ℝ)/N) with hHn
  have hzero : Hn 0 = 0 := by simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have hlast : Hn N = 0 := by
    simp [Hn, ProSto.Markov.wrightFisherDiffusionTime]
  have key := wf_comparison (fun y => mR N y - Hn y.val / 2) ?_ ?_ ?_ x
  · simp only [Hn] at key; linarith
  · simp [hzero, mR_boundary0]
  · simp only [Fin.val_last, hlast, mR_boundaryN]; simp
  · intro z hz
    have hp := interior_p z hz
    simp only [mul_sub, sum_sub_distrib, mR_step z hz]
    have hs : ∑ y : Fin (N+1), (wrightFisherKernel N z y).toReal * (Hn y.val / 2) =
        bsum N ((z.val:ℝ)/N) Hn / 2 := by
      rw [← kernel_sum_eq_bsum, sum_div]; refine sum_congr rfl fun _ _ => by ring
    rw [hs]
    have := gen_chi2 (NeZero.pos N) hp
    simp only [Hn] at this ⊢; linarith

theorem mStar_pos {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < mStar p := by
  have h1 : p * log p < 0 := mul_neg_of_pos_of_neg hp.1 (log_neg hp.1 hp.2)
  have h2 : (1 - p) * log (1 - p) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hp.2]) (log_neg (by linarith [hp.2]) (by linarith [hp.1]))
  simp only [ProSto.Markov.wrightFisherDiffusionTime]; linarith

open Filter Topology in
/-- Uniform diffusion approximation: `sup_x |m_d(x)/d - m_*(x/d)| → 0`. -/
theorem meanExtinction_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ x : Fin (N+1),
      |(wrightFisherMeanExtinction N x).toReal / N - mStar ((x.val:ℝ)/N)| ≤ ε := by
  set ε1 := min 1 (ε/4)
  set η1 := min 1 (ε/6)
  set η2 := min 1 (ε/5)
  have hε1 : 0 < ε1 := lt_min one_pos (by linarith)
  have hη1 : 0 < η1 := lt_min one_pos (by linarith)
  have hη2 : 0 < η2 := lt_min one_pos (by linarith)
  have c1 : 0 < η1^2/36 * ε1 := by positivity
  have c2 : 0 < (η2 * (η2^2/36) / 4)^2 * η2 := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max 2 (max (2 / (η1^2/36 * ε1)) (4 / ((η2 * (η2^2/36) / 4)^2 * η2))))
  refine ⟨N0, fun N _ hN x => ?_⟩
  have hNN : (max 2 (max (2 / (η1^2/36 * ε1)) (4 / ((η2 * (η2^2/36) / 4)^2 * η2)))) ≤ (N:ℝ) :=
    hN0.trans (by exact_mod_cast hN)
  have hN2 : (2:ℝ) ≤ N := (le_max_left _ _).trans hNN
  have hNp : (0:ℝ) < N := by linarith
  have hb1 : 2 ≤ (N:ℝ) * (η1^2/36) * ε1 := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hNN)
    rw [div_le_iff₀ c1] at this; linarith
  have hb2 : 4 ≤ (N:ℝ) * (η2 * (η2^2/36) / 4)^2 * η2 := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hNN)
    rw [div_le_iff₀ c2] at this; linarith
  have hU := mR_upper hε1 (min_le_left _ _) hη1 hN2 hb1 x
  have hL := mR_lower hη2 (min_le_left _ _) hb2 x
  set m := mStar ((x.val:ℝ)/N)
  have hm0 : 0 ≤ m := mStar_nonneg (div_mem_unit (NeZero.pos N) (Nat.lt_succ_iff.mp x.isLt))
  have hm2 : m ≤ 2 := mStar_le_two (div_mem_unit (NeZero.pos N) (Nat.lt_succ_iff.mp x.isLt))
  change |mR N x / N - m| ≤ ε
  have hU' : mR N x / N ≤ (1 + ε1) * m + 3 * η1 := by
    rw [div_le_iff₀ hNp]
    have := min_le_right (N * m) (η1 * N)
    nlinarith
  have hL' : (1 / (1 + 2*η2)) * (m - η2) ≤ mR N x / N := by
    rw [le_div_iff₀ hNp]; nlinarith
  have hε1' : ε1 ≤ ε/4 := min_le_right _ _
  have hη1' : η1 ≤ ε/6 := min_le_right _ _
  have hη2' : η2 ≤ ε/5 := min_le_right _ _
  have hLa : m - 5 * η2 ≤ (1 / (1 + 2*η2)) * (m - η2) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  rw [abs_le]; constructor <;> nlinarith

open Filter Topology in
/-- Sequential form: if `d_n → ∞` and `x_n/d_n → p`, then `m_{d_n}(x_n)/d_n → m_*(p)`. -/
theorem meanExtinction_tendsto (d : ℕ → ℕ) [hd : ∀ n, NeZero (d n)] (x : ∀ n, Fin (d n + 1))
    (p : ℝ) (hdlim : Tendsto d atTop atTop)
    (hx : Tendsto (fun n => ((x n).val : ℝ) / d n) atTop (𝓝 p)) :
    Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal / d n) atTop
      (𝓝 (mStar p)) := by
  have hc : Tendsto (fun n => mStar (((x n).val : ℝ) / d n)) atTop (𝓝 (mStar p)) :=
    (ProSto.Markov.wrightFisherDiffusionTime_continuous.tendsto p).comp hx
  have hdiff : Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal / d n -
      mStar (((x n).val : ℝ) / d n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := meanExtinction_uniform (ε/2) (by linarith)
    obtain ⟨n0, hn0⟩ := (tendsto_atTop_atTop.mp hdlim) N0
    refine ⟨n0, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hN0 (d n) (hn0 n hn) (x n)) (by linarith)
  have := hdiff.add hc
  simp only [sub_add_cancel, zero_add] at this
  exact this

end Chain

end ProSto.Markov.WFDiff

namespace ProSto.Markov

open Filter Topology MeasureTheory
open scoped ENNReal

/-- `ch-markov.tex` lines 4349–4352: when `x/d → p` as `d → ∞`, the vector
`m/d` (with `m(x) = E^x(T)` the actual mean extinction time of the Wright–Fisher
chain) approaches the function `m_* : [0,1] → ℝ_+`, which solves
`p(1-p) m_*''(p) = -2` on `(0,1)` with `m_*(0) = m_*(1) = 0` (and is the unique
such solution among functions continuous on `[0,1]` and twice differentiable on
`(0,1)`).  The limit holds for every `p` (in particular every `p ∈ (0,1)`) and
the approach is uniform in `x`: `sup_x |m_d(x)/d - m_*(x/d)| → 0`. -/
theorem source_wrightFisher_meanExtinction_diffusion_limit :
    (∀ (d : ℕ → ℕ) [∀ n, NeZero (d n)] (x : ∀ n, Fin (d n + 1)) (p : ℝ),
      Tendsto d atTop atTop → Tendsto (fun n => ((x n).val : ℝ) / d n) atTop (𝓝 p) →
      Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal / d n) atTop
        (𝓝 (wrightFisherDiffusionTime p))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ x : Fin (N+1),
      |(wrightFisherMeanExtinction N x).toReal / N - wrightFisherDiffusionTime ((x.val:ℝ)/N)| ≤ ε) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, 0 ≤ wrightFisherDiffusionTime p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt wrightFisherDiffusionTime (-2 * (log p - log (1 - p))) p ∧
      HasDerivAt (fun p => -2 * (log p - log (1 - p))) (-2 * (1 / p + 1 / (1 - p))) p ∧
      p * (1 - p) * (-2 * (1 / p + 1 / (1 - p))) = -2) ∧
    wrightFisherDiffusionTime 0 = 0 ∧ wrightFisherDiffusionTime 1 = 0 ∧
    (∀ (f f' f'' : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (f' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f' (f'' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, p * (1 - p) * f'' p = -2) →
      f 0 = 0 → f 1 = 0 → ∀ p ∈ Set.Icc (0:ℝ) 1, f p = wrightFisherDiffusionTime p) := by
  obtain ⟨hode, h0, h1, hnn, huniq⟩ := source_wrightFisher_diffusion_boundary_problem
  exact ⟨fun d _ x p hd hx => WFDiff.meanExtinction_tendsto d x p hd hx,
    WFDiff.meanExtinction_uniform, hnn, hode, h0, h1, huniq⟩

/-- `ch-markov.tex` lines 4353–4357: the solution of the boundary problem is
`m_*(p) = -2 (p log p + (1-p) log (1-p))` (every solution equals this formula on
`[0,1]`), and therefore `m(x) ≈ d m_*(x/d)` when `d ≫ 1`, in the precise senses:
`|m_d(x) - d m_*(x/d)| ≤ ε d` for all `x` once `d` is large (uniform `o(d)`), and,
when `x/d → p ∈ (0,1)`, `m_d(x) / (d m_*(x/d)) → 1`. -/
theorem source_wrightFisher_meanExtinction_diffusion_formula :
    (∀ (f f' f'' : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (f' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f' (f'' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, p * (1 - p) * f'' p = -2) →
      f 0 = 0 → f 1 = 0 →
      ∀ p ∈ Set.Icc (0:ℝ) 1, f p = -2 * (p * log p + (1 - p) * log (1 - p))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ x : Fin (N+1),
      |(wrightFisherMeanExtinction N x).toReal - N * wrightFisherDiffusionTime ((x.val:ℝ)/N)| ≤
        ε * N) ∧
    (∀ (d : ℕ → ℕ) [∀ n, NeZero (d n)] (x : ∀ n, Fin (d n + 1)) (p : ℝ),
      p ∈ Set.Ioo (0:ℝ) 1 → Tendsto d atTop atTop →
      Tendsto (fun n => ((x n).val : ℝ) / d n) atTop (𝓝 p) →
      Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal /
        (d n * wrightFisherDiffusionTime (((x n).val : ℝ) / d n))) atTop (𝓝 1)) := by
  refine ⟨fun f f' f'' hc h1 h2 h3 h0 h1' p hp =>
    source_wrightFisher_diffusion_boundary_problem.2.2.2.2 f f' f'' hc h1 h2 h3 h0 h1' p hp,
    fun ε hε => ?_, fun d _ x p hp hd hx => ?_⟩
  · obtain ⟨N0, hN0⟩ := WFDiff.meanExtinction_uniform ε hε
    refine ⟨N0, fun N _ hN x => ?_⟩
    have hNp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have := hN0 N hN x
    have e : (wrightFisherMeanExtinction N x).toReal - N * wrightFisherDiffusionTime ((x.val:ℝ)/N)
        = N * ((wrightFisherMeanExtinction N x).toReal / N -
          wrightFisherDiffusionTime ((x.val:ℝ)/N)) := by field_simp
    rw [e, abs_mul, abs_of_pos hNp, mul_comm ε]
    exact mul_le_mul_of_nonneg_left this hNp.le
  · have hm := WFDiff.meanExtinction_tendsto d x p hd hx
    have hc : Tendsto (fun n => wrightFisherDiffusionTime (((x n).val : ℝ) / d n)) atTop
        (𝓝 (wrightFisherDiffusionTime p)) :=
      (wrightFisherDiffusionTime_continuous.tendsto p).comp hx
    have hpos := WFDiff.mStar_pos hp
    have := hm.div hc hpos.ne'
    rw [div_self hpos.ne'] at this
    refine this.congr fun n => ?_
    simp only [Pi.div_apply, div_div]

/-- `ch-markov.tex` lines 4346–4378 (whole passage): the mean extinction time
`m(x) = E^x(T)` of the Wright–Fisher chain is the actual expectation of `T`, is
finite, vanishes on `{0,d}` and satisfies `m(x) = 1 + ∑_y P(x,y) m(y)` off
`{0,d}` (theorem `th:abs`); the diffusion limit `m_d(x_d)/d → m_*(p)`
(uniformly, `sup_x |m_d(x)/d - m_*(x/d)| → 0`); `m_*` is the unique solution of
`p(1-p) m'' = -2`, `m(0) = m(1) = 0`, given by the displayed formula; the
balanced case `x/d → 1/2` gives `m/d → 2 log 2 ∈ (1.386, 1.387)`.  For the very
unbalanced state `x = 1` we prove the order of magnitude
`log d ≤ m_d(1) ≤ 10 log d + 10` (`d ≥ 72`); the sharp constant `2 log d` of the
source's heuristic is not claimed here. -/
theorem source_wrightFisher_meanExtinction_passage {Ω : Type*} [MeasurableSpace Ω] :
    (∀ (N : ℕ) [NeZero N] (S : SourceMarkovProcess Ω (Fin (N+1))) (x : Fin (N+1)),
      S.initialLaw = constructCmPointInitialLaw x → S.transition = wrightFisherKernel N →
      (∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (wrightFisherBoundary N) (S.trajectory ω))
        ∂S.measure) = wrightFisherMeanExtinction N x) ∧
    (∀ (N : ℕ) [NeZero N], (∀ x, wrightFisherMeanExtinction N x < ⊤) ∧
      (∀ x ∈ wrightFisherBoundary N, wrightFisherMeanExtinction N x = 0) ∧
      (∀ x ∉ wrightFisherBoundary N, (wrightFisherMeanExtinction N x).toReal =
        1 + ∑ y, (wrightFisherKernel N x y).toReal * (wrightFisherMeanExtinction N y).toReal)) ∧
    (∀ (d : ℕ → ℕ) [∀ n, NeZero (d n)] (x : ∀ n, Fin (d n + 1)) (p : ℝ),
      Tendsto d atTop atTop → Tendsto (fun n => ((x n).val : ℝ) / d n) atTop (𝓝 p) →
      Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal / d n) atTop
        (𝓝 (-2 * (p * log p + (1 - p) * log (1 - p))))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ x : Fin (N+1),
      |(wrightFisherMeanExtinction N x).toReal - N * wrightFisherDiffusionTime ((x.val:ℝ)/N)| ≤
        ε * N) ∧
    (∀ (f f' f'' : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (f' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f' (f'' p) p) →
      (∀ p ∈ Set.Ioo (0:ℝ) 1, p * (1 - p) * f'' p = -2) →
      f 0 = 0 → f 1 = 0 →
      ∀ p ∈ Set.Icc (0:ℝ) 1, f p = -2 * (p * log p + (1 - p) * log (1 - p))) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, p * (1 - p) * (-2 * (1 / p + 1 / (1 - p))) = -2 ∧
      HasDerivAt wrightFisherDiffusionTime (-2 * (log p - log (1 - p))) p ∧
      HasDerivAt (fun p => -2 * (log p - log (1 - p))) (-2 * (1 / p + 1 / (1 - p))) p) ∧
    (∀ (d : ℕ → ℕ) [∀ n, NeZero (d n)] (x : ∀ n, Fin (d n + 1)),
      Tendsto d atTop atTop → Tendsto (fun n => ((x n).val : ℝ) / d n) atTop (𝓝 (1/2)) →
      Tendsto (fun n => (wrightFisherMeanExtinction (d n) (x n)).toReal / d n) atTop
        (𝓝 (2 * log 2))) ∧
    1.386 < 2 * log 2 ∧ 2 * log 2 < 1.387 ∧
    (∀ (N : ℕ) [NeZero N] (h : 72 ≤ N),
      log N ≤ (wrightFisherMeanExtinction N ⟨1, by omega⟩).toReal ∧
      (wrightFisherMeanExtinction N ⟨1, by omega⟩).toReal ≤ 10 * log N + 10) := by
  obtain ⟨hlim, hunif, hnn, hode, h0, h1, huniq⟩ := source_wrightFisher_meanExtinction_diffusion_limit
  obtain ⟨hform, hunifd, -⟩ := source_wrightFisher_meanExtinction_diffusion_formula
  obtain ⟨-, hhalf1, hhalf2⟩ := source_wrightFisher_diffusion_half 1
  refine ⟨fun N _ S x hν hK =>
      (source_wrightFisher_mean_extinction_equation (Ω := Ω) (N := N)).1 S x hν hK,
    fun N _ => ⟨(source_wrightFisher_mean_extinction_equation (Ω := Ω) (N := N)).2.2.2.1,
      (source_wrightFisher_mean_extinction_equation (Ω := Ω) (N := N)).2.1,
      (source_wrightFisher_mean_extinction_equation (Ω := Ω) (N := N)).2.2.2.2⟩,
    fun d _ x p hd hx => hlim d x p hd hx, hunifd, hform,
    fun p hp => ⟨(hode p hp).2.2, (hode p hp).1, (hode p hp).2.1⟩,
    fun d _ x hd hx => ?_, hhalf1, hhalf2, fun N _ h => ?_⟩
  · have := hlim d x (1/2) hd hx
    have e : wrightFisherDiffusionTime (1/2) = 2 * log 2 := by
      have := (source_wrightFisher_diffusion_half 1).1; simpa using this
    rwa [e] at this
  · have hN2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hNp : (0:ℝ) < N := by linarith
    have hsc := source_wrightFisher_diffusion_boundary_scale.1 N hN2
    have hv : ((⟨1, by omega⟩ : Fin (N+1)).val : ℝ) / N = 1 / N := by simp
    have hlow := WFDiff.mR_half_lower (N := N) ⟨1, by omega⟩
    have hb1 : 2 ≤ (N:ℝ) * ((1:ℝ)^2/36) * 1 := by
      have : (72:ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hup := WFDiff.mR_upper (N := N) one_pos le_rfl one_pos hN2 hb1 ⟨1, by omega⟩
    rw [hv] at hlow hup
    have hmin := min_le_left ((N:ℝ) * wrightFisherDiffusionTime (1 / N)) (1 * N)
    simp only [WFDiff.mR] at hlow hup
    constructor <;> nlinarith

end ProSto.Markov
