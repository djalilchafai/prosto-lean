import ProSto.Poisson.SourceImmigrationDeathTransitionLaw

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial Finset
open scoped ENNReal NNReal unitInterval Topology

/-! ch-poisson.tex 2179–2180 (M/M/∞ / immigration–death queue): the explicit
kernels `P_t(n,·) = Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)` of the display
2171–2178 form a semigroup and `∂_{t=0+} P_t(n,m) = Q(n,m)`.

Elementary proof: binomial thinning `∑_i Bin(n,p)(i) Bin(i,q)(a) = Bin(n,pq)(a)`
and Vandermonde `Bin(k+j,q) = Bin(k,q) * Bin(j,q)` (coefficients of
`(qX + 1 - q)^k`), Poisson thinning (`thin_hasSum`, accepted), Poisson
convolution `Poi(u) * Poi(v) = Poi(u+v)`, and the derivative of the finite
sum defining `P_t(n,m)`. The semigroup identity is proved for all real `s,t`
for the formula and stated for `s,t ≥ 0` for the measures. -/

noncomputable section
namespace ProSto.Poisson

/-- Binomial weights `C(k,a) q^a (1-q)^(k-a)`. -/
def mmBinW (k : ℕ) (q : ℝ) (a : ℕ) : ℝ := (k.choose a) * q ^ a * (1 - q) ^ (k - a)

def mmGenPoly (q : ℝ) : ℝ[X] := C q * X + C (1 - q)

theorem mmGenPoly_pow_coeff (q : ℝ) (k a : ℕ) :
    ((mmGenPoly q) ^ k).coeff a = mmBinW k q a := by
  rw [mmGenPoly, add_pow]
  have h : ∀ i ∈ range (k + 1), (C q * X) ^ i * C (1 - q) ^ (k - i) * ((k.choose i : ℕ) : ℝ[X]) =
      C (q ^ i * (1 - q) ^ (k - i) * (k.choose i)) * X ^ i := by
    intro i _
    rw [← Polynomial.C_eq_natCast, mul_pow, ← C_pow, ← C_pow, C_mul, C_mul]; ring
  rw [Finset.sum_congr rfl h, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with ha
  · unfold mmBinW; ring
  · simp only [Finset.mem_range, not_lt] at ha
    unfold mmBinW; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem mmBinW_add (k j : ℕ) (q : ℝ) (a : ℕ) :
    mmBinW (k + j) q a = ∑ x ∈ antidiagonal a, mmBinW k q x.1 * mmBinW j q x.2 := by
  rw [← mmGenPoly_pow_coeff, pow_add, coeff_mul]
  simp_rw [mmGenPoly_pow_coeff]

theorem mmBinW_thin (n : ℕ) (p q : ℝ) (a : ℕ) :
    ∑ i ∈ range (n + 1), mmBinW n p i * mmBinW i q a = mmBinW n (p * q) a := by
  have hpoly : ∑ i ∈ range (n + 1), C (mmBinW n p i) * (mmGenPoly q) ^ i =
      (mmGenPoly (p * q)) ^ n := by
    have he : mmGenPoly (p * q) = C p * mmGenPoly q + C (1 - p) := by
      simp only [mmGenPoly, C_mul, C_sub, C_1]; ring
    rw [he, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.C_eq_natCast, mul_pow, ← C_pow, ← C_pow, mmBinW, C_mul, C_mul]; ring
  have := congrArg (fun P : ℝ[X] => P.coeff a) hpoly
  simp only [finsetSum_coeff, coeff_C_mul, mmGenPoly_pow_coeff] at this
  exact this

theorem poiW_conv (u v : ℝ) (N : ℕ) :
    ∑ x ∈ antidiagonal N, poiW u x.1 * poiW v x.2 = poiW (u + v) N := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold poiW
  rw [add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only
  rw [Nat.cast_choose ℝ hk', neg_add, Real.exp_add]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((N - k).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem mk_poiW_mul (u v : ℝ) :
    PowerSeries.mk (poiW u) * PowerSeries.mk (poiW v) = PowerSeries.mk (poiW (u + v)) := by
  ext N
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_mk]
  exact poiW_conv u v N

/-- `e^{-μt}`. -/
def mmP (mu t : ℝ) : ℝ := exp (-(mu * t))
/-- `λ(1-e^{-μt})/μ`. -/
def mmR (lam mu t : ℝ) : ℝ := lam * (1 - exp (-(mu * t))) / mu

/-- The explicit kernel `P_t(n,m) = (Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ))({m})`. -/
def mmKer (lam mu t : ℝ) (n m : ℕ) : ℝ :=
  ∑ x ∈ antidiagonal m, mmBinW n (mmP mu t) x.1 * poiW (mmR lam mu t) x.2

theorem mmBinW_eq_zero_of_lt {n i : ℕ} (h : n < i) (q : ℝ) : mmBinW n q i = 0 := by
  simp [mmBinW, Nat.choose_eq_zero_of_lt h]

/-- Reindexing a sum over antidiagonals when the first index is bounded by `n`. -/
theorem sum_antidiagonal_eq_range_ite (n m : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ i j, n < i → F i j = 0) :
    ∑ x ∈ antidiagonal m, F x.1 x.2 = ∑ i ∈ range (n + 1), if i ≤ m then F i (m - i) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ i ∈ range (m + 1), F i (m - i) =
      ∑ i ∈ range (m + 1), if i ≤ m then F i (m - i) else 0 :=
    Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  simp only
  rw [h1, Finset.sum_subset (s₁ := range (m + 1)) (s₂ := range (n + m + 2))
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i _ hi => by simp only [Finset.mem_range] at hi; rw [ite_eq_right (by omega)]),
    Finset.sum_subset (s₁ := range (n + 1)) (s₂ := range (n + m + 2))
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i _ hi => by
      simp only [Finset.mem_range] at hi
      split_ifs <;> simp [hF i _ (by omega)])]

theorem mmKer_step_one (lam mu s t : ℝ) (k l : ℕ) :
    HasSum (fun j => poiW (mmR lam mu s) j * mmKer lam mu t (k + j) l)
      (∑ x ∈ antidiagonal l, (∑ y ∈ antidiagonal x.1, mmBinW k (mmP mu t) y.1 *
        poiW (mmR lam mu s * mmP mu t) y.2) * poiW (mmR lam mu t) x.2) := by
  have h : ∀ j, poiW (mmR lam mu s) j * mmKer lam mu t (k + j) l =
      ∑ x ∈ antidiagonal l, ∑ y ∈ antidiagonal x.1, mmBinW k (mmP mu t) y.1 *
        poiW (mmR lam mu t) x.2 * (poiW (mmR lam mu s) j * mmBinW j (mmP mu t) y.2) := by
    intro j
    rw [mmKer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mmBinW_add, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  simp_rw [h]
  have hv : (∑ x ∈ antidiagonal l, (∑ y ∈ antidiagonal x.1, mmBinW k (mmP mu t) y.1 *
        poiW (mmR lam mu s * mmP mu t) y.2) * poiW (mmR lam mu t) x.2) =
      ∑ x ∈ antidiagonal l, ∑ y ∈ antidiagonal x.1, mmBinW k (mmP mu t) y.1 *
        poiW (mmR lam mu t) x.2 * poiW (mmR lam mu s * mmP mu t) y.2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hv]
  refine hasSum_sum fun x _ => hasSum_sum fun y _ => ?_
  exact (thin_hasSum (mmR lam mu s) (mmP mu t) y.2).mul_left
      (mmBinW k (mmP mu t) y.1 * poiW (mmR lam mu t) x.2)

theorem mmKer_step_two (lam mu s t : ℝ) (n l : ℕ) :
    HasSum (fun m => mmKer lam mu s n m * mmKer lam mu t m l)
      (∑ i ∈ range (n + 1), mmBinW n (mmP mu s) i *
        ∑ x ∈ antidiagonal l, (∑ y ∈ antidiagonal x.1, mmBinW i (mmP mu t) y.1 *
          poiW (mmR lam mu s * mmP mu t) y.2) * poiW (mmR lam mu t) x.2) := by
  set F : ℕ → ℕ → ℝ := fun i j =>
    mmBinW n (mmP mu s) i * (poiW (mmR lam mu s) j * mmKer lam mu t (i + j) l) with hFdef
  have hF : ∀ i j, n < i → F i j = 0 := fun i j h => by
    simp [hFdef, mmBinW_eq_zero_of_lt h]
  have heq : ∀ m, mmKer lam mu s n m * mmKer lam mu t m l =
      ∑ i ∈ range (n + 1), if i ≤ m then F i (m - i) else 0 := by
    intro m
    rw [← sum_antidiagonal_eq_range_ite n m F hF, mmKer, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [hFdef, hx]; ring
  simp_rw [heq]
  refine hasSum_sum fun i _ => ?_
  have h1 := (mmKer_step_one lam mu s t i l).mul_left (mmBinW n (mmP mu s) i)
  rw [← hasSum_nat_add_iff' i]
  have h0 : ∑ m ∈ range i, (if i ≤ m then F i (m - i) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [ite_eq_right (by simp only [Finset.mem_range] at hm; omega)]
  rw [h0, sub_zero]
  convert h1 using 1
  funext j
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

theorem mmP_add (mu s t : ℝ) : mmP mu s * mmP mu t = mmP mu (s + t) := by
  unfold mmP; rw [← Real.exp_add]; ring_nf

theorem mmR_add (lam mu s t : ℝ) (hm : mu ≠ 0) :
    mmR lam mu s * mmP mu t + mmR lam mu t = mmR lam mu (s + t) := by
  unfold mmR mmP
  have : exp (-(mu * (s + t))) = exp (-(mu * s)) * exp (-(mu * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; field_simp; ring

/-- Chapman–Kolmogorov for the explicit kernels: `∑_m P_s(n,m) P_t(m,l) = P_{s+t}(n,l)`. -/
theorem mmKer_semigroup (lam mu : ℝ) (hm : mu ≠ 0) (s t : ℝ) (n l : ℕ) :
    HasSum (fun m => mmKer lam mu s n m * mmKer lam mu t m l) (mmKer lam mu (s + t) n l) := by
  convert mmKer_step_two lam mu s t n l using 1
  -- regroup
  have hreg : (∑ i ∈ range (n + 1), mmBinW n (mmP mu s) i *
        ∑ x ∈ antidiagonal l, (∑ y ∈ antidiagonal x.1, mmBinW i (mmP mu t) y.1 *
          poiW (mmR lam mu s * mmP mu t) y.2) * poiW (mmR lam mu t) x.2) =
      ∑ x ∈ antidiagonal l, (∑ y ∈ antidiagonal x.1,
        (∑ i ∈ range (n + 1), mmBinW n (mmP mu s) i * mmBinW i (mmP mu t) y.1) *
          poiW (mmR lam mu s * mmP mu t) y.2) * poiW (mmR lam mu t) x.2 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hreg]
  simp_rw [mmBinW_thin, mmP_add]
  have hps := congrArg (PowerSeries.coeff l)
    (mul_assoc (PowerSeries.mk (mmBinW n (mmP mu (s + t))))
      (PowerSeries.mk (poiW (mmR lam mu s * mmP mu t))) (PowerSeries.mk (poiW (mmR lam mu t))))
  rw [mk_poiW_mul, mmR_add lam mu s t hm] at hps
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at hps
  rw [mmKer, ← hps]

/-- Value of the derivative at `0` of the `(i,j)` term. -/
def mmDerivTerm (lam mu : ℝ) (n i j : ℕ) : ℝ :=
  if i = n ∧ j = 0 then -((n : ℝ) * mu) - lam else if i = n ∧ j = 1 then lam
  else if i + 1 = n ∧ j = 0 then (n : ℝ) * mu else 0

theorem mmP_hasDerivAt (mu : ℝ) : HasDerivAt (fun t => mmP mu t) (-mu) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => -(mu * t)) (-mu) 0 := by
    have := (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
    convert this using 1
    · funext t; simp
    · simp
  have := h1.exp
  unfold mmP; convert this using 1; simp

theorem mmR_hasDerivAt (lam mu : ℝ) (hm : mu ≠ 0) : HasDerivAt (fun t => mmR lam mu t) lam 0 := by
  have := (((mmP_hasDerivAt mu).const_sub 1).const_mul lam).div_const mu
  have he : (fun t => mmR lam mu t) = fun t => lam * (1 - mmP mu t) / mu := rfl
  rw [he]; convert this using 1; field_simp

theorem mmTerm_hasDerivAt (lam mu : ℝ) (hm : mu ≠ 0) (n i j : ℕ) :
    HasDerivAt (fun t => mmBinW n (mmP mu t) i * poiW (mmR lam mu t) j)
      (mmDerivTerm lam mu n i j) 0 := by
  have hp := mmP_hasDerivAt mu
  have hr := mmR_hasDerivAt lam mu hm
  have hb := ((hp.pow i).const_mul (n.choose i : ℝ)).mul ((hp.const_sub 1).pow (n - i))
  have hq := (((hr.neg.exp).mul (hr.pow j)).div_const (j.factorial : ℝ))
  have h := hb.mul hq
  have hfun : (fun t => mmBinW n (mmP mu t) i * poiW (mmR lam mu t) j) =
      fun t => (n.choose i : ℝ) * mmP mu t ^ i * (1 - mmP mu t) ^ (n - i) *
        (exp (-mmR lam mu t) * mmR lam mu t ^ j / (j.factorial : ℝ)) := by
    funext t; simp only [mmBinW, poiW]
  rw [hfun]
  convert h using 1
  have hp0 : mmP mu 0 = 1 := by simp [mmP]
  have hr0 : mmR lam mu 0 = 0 := by simp [mmR]
  rw [hp0, hr0]
  unfold mmDerivTerm
  rcases Nat.lt_or_ge n i with hni | hin
  · rw [Nat.choose_eq_zero_of_lt hni]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  obtain ⟨d, hd⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
  subst hd
  rw [show i + d - i = d by omega]
  rcases d with _ | _ | d <;> rcases j with _ | _ | j <;>
    simp [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, hp0, hr0, Nat.factorial] <;> ring

theorem mmKer_hasDerivAt (lam mu : ℝ) (hm : mu ≠ 0) (n m : ℕ) :
    HasDerivAt (fun t => mmKer lam mu t n m) (immigrationDeathGenerator lam mu n m) 0 := by
  have h := HasDerivAt.sum (u := antidiagonal m) (x := 0)
    (A := fun x t => mmBinW n (mmP mu t) x.1 * poiW (mmR lam mu t) x.2)
    (fun x _ => mmTerm_hasDerivAt lam mu hm n x.1 x.2)
  unfold mmKer
  convert h using 1
  · funext t; simp
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  unfold immigrationDeathGenerator bdGen
  by_cases h1 : m + 1 = n
  · rw [ite_eq_left h1, Finset.sum_eq_single m]
    · subst h1; simp [mmDerivTerm]
    · intro b hb hbm; simp only [Finset.mem_range] at hb
      unfold mmDerivTerm; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro h; simp at h
  rw [ite_eq_right h1]
  by_cases h2 : m = n + 1
  · rw [ite_eq_left h2, Finset.sum_eq_single n]
    · simp [mmDerivTerm, h2]
    · intro b hb hbm; simp only [Finset.mem_range] at hb
      unfold mmDerivTerm; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro h; simp at h; omega
  rw [ite_eq_right h2]
  by_cases h3 : m = n
  · rw [ite_eq_left h3, Finset.sum_eq_single n]
    · simp [mmDerivTerm, h3]; ring
    · intro b hb hbm; simp only [Finset.mem_range] at hb
      unfold mmDerivTerm; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro h; simp at h; omega
  rw [ite_eq_right h3]
  symm
  refine Finset.sum_eq_zero fun b hb => ?_
  simp only [Finset.mem_range] at hb
  unfold mmDerivTerm; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem poiW_hasSum (r : ℝ) : HasSum (poiW r) 1 := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  convert hs using 1
  funext n; unfold poiW; ring

theorem mmBinW_sum (n : ℕ) (p : ℝ) : ∑ i ∈ range (n + 1), mmBinW n p i = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mmBinW; ring

/-- Each row of `P_t` is a probability: `∑_m P_t(n,m) = 1`. -/
theorem mmKer_row_hasSum (lam mu t : ℝ) (n : ℕ) : HasSum (fun m => mmKer lam mu t n m) 1 := by
  set F : ℕ → ℕ → ℝ := fun i j => mmBinW n (mmP mu t) i * poiW (mmR lam mu t) j with hFdef
  have hF : ∀ i j, n < i → F i j = 0 := fun i j h => by simp [hFdef, mmBinW_eq_zero_of_lt h]
  have heq : ∀ m, mmKer lam mu t n m = ∑ i ∈ range (n + 1), if i ≤ m then F i (m - i) else 0 :=
    fun m => sum_antidiagonal_eq_range_ite n m F hF
  simp_rw [heq]
  rw [← mmBinW_sum n (mmP mu t)]
  refine hasSum_sum fun i _ => ?_
  rw [← hasSum_nat_add_iff' i]
  have h0 : ∑ m ∈ range i, (if i ≤ m then F i (m - i) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [ite_eq_right (by simp only [Finset.mem_range] at hm; omega)]
  rw [h0, sub_zero]
  have h1 := (poiW_hasSum (mmR lam mu t)).mul_left (mmBinW n (mmP mu t) i)
  rw [mul_one] at h1
  convert h1 using 1
  funext j
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

/-- `P_0 = I`. -/
theorem mmKer_zero (lam mu : ℝ) (n m : ℕ) : mmKer lam mu 0 n m = if n = m then 1 else 0 := by
  have hp0 : mmP mu 0 = 1 := by simp [mmP]
  have hr0 : mmR lam mu 0 = 0 := by simp [mmR]
  unfold mmKer
  rw [hp0, hr0, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ range (m + 1), mmBinW n 1 i * poiW 0 (m - i) =
      if i = n ∧ m - i = 0 then 1 else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold mmBinW poiW
    rcases Nat.lt_trichotomy i n with h | h | h
    · rw [ite_eq_right (by omega)]
      have : n - i ≠ 0 := by omega
      simp [this]
    · subst h
      rcases Nat.eq_zero_or_pos (m - i) with h' | h'
      · rw [ite_eq_left ⟨rfl, h'⟩, h']; simp
      · rw [ite_eq_right (by omega)]; simp [h'.ne']
    · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt h]; simp
  simp only
  rw [Finset.sum_congr rfl hterm]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left rfl, Finset.sum_eq_single n]
    · simp
    · intro b _ hb; rw [ite_eq_right (by omega)]
    · intro h; simp at h
  · rw [ite_eq_right hnm]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]

/-- The explicit kernel is the displayed law `Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)`. -/
theorem mmKer_eq_measure (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 < mu) {t : ℝ} (ht : 0 ≤ t)
    (n m : ℕ) :
    mmKer lam mu t n m = (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)).real {m} := by
  rw [measureReal_def, binomial_conv_poisson_singleton, ENNReal.toReal_ofReal]
  · unfold mmKer
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mmSurvProb_val mu t (mul_nonneg hm.le ht),
      mmImmRate_coe lam mu t hl hm ht]
    rfl
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg binomial_nonneg (by unfold poiW; positivity)

/-- ch-poisson.tex 2179–2180 («on vérifie que c'est un semi-groupe et que
`∂_{t=0+} P_t(n,m) = Q(n,m)`»), for the explicit kernels
`P_t(n,·) = Bin(n,e^{-μt}) * Poi(λ(1-e^{-μt})/μ)` of the display 2171–2178
(`λ > 0`, `μ > 0`, `t ≥ 0`), with `Q` the M/M/∞ generator of lines 2150–2162:
`P_0 = I`, every row is a probability, Chapman–Kolmogorov
`∑_m P_s(n,m) P_t(m,l) = P_{s+t}(n,l)` for `s,t ≥ 0`, and the right derivative
at `0` of `t ↦ P_t(n,m)` is `Q(n,m)`. -/
theorem source_immigrationDeath_explicit_semigroup (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    (∀ t, 0 ≤ t → (mmSurvProb mu t : ℝ) = exp (-(mu * t)) ∧
      (mmImmRate lam mu t : ℝ) = lam * (1 - exp (-(mu * t))) / mu) ∧
    (∀ n m, (Bin(n, mmSurvProb mu 0) ∗ Po(mmImmRate lam mu 0)).real {m} = if n = m then 1 else 0) ∧
    (∀ t, 0 ≤ t → ∀ n,
      HasSum (fun m => (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)).real {m}) 1) ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → ∀ n l,
      HasSum (fun m => (Bin(n, mmSurvProb mu s) ∗ Po(mmImmRate lam mu s)).real {m} *
          (Bin(m, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)).real {l})
        ((Bin(n, mmSurvProb mu (s + t)) ∗ Po(mmImmRate lam mu (s + t))).real {l})) ∧
    (∀ n m, HasDerivWithinAt
      (fun t => (Bin(n, mmSurvProb mu t) ∗ Po(mmImmRate lam mu t)).real {m})
      (immigrationDeathGenerator lam mu n m) (Ici 0) 0) := by
  have hK := fun {t : ℝ} (ht : 0 ≤ t) n m => (mmKer_eq_measure lam mu hl.le hm ht n m).symm
  refine ⟨fun t ht => ⟨mmSurvProb_val mu t (mul_nonneg hm.le ht),
      mmImmRate_coe lam mu t hl.le hm ht⟩, fun n m => ?_, fun t ht n => ?_,
    fun s t hs ht n l => ?_, fun n m => ?_⟩
  · rw [hK le_rfl, mmKer_zero]
  · simp_rw [hK ht]; exact mmKer_row_hasSum lam mu t n
  · simp_rw [hK hs, hK ht, hK (add_nonneg hs ht)]
    exact mmKer_semigroup lam mu hm.ne' s t n l
  · refine (mmKer_hasDerivAt lam mu hm.ne' n m).hasDerivWithinAt.congr
      (fun t ht => hK ht n m) (hK le_rfl n m)

end ProSto.Poisson
