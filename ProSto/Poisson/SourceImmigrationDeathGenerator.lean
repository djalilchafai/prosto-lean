import ProSto.Markov.SourceBirthDeathSpecialCases
import ProSto.Poisson.NonExplosionFullSourceTheorem
import ProSto.Poisson.CtmcActualGeneratorRow

/-! ch-poisson.tex 2146–2170 and 2208–2220: the M/M/∞ (immigration–death)
and M/M/s generators.

* rates `λ(n) = λ + nμ`, kernel `P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`,
  `Q = D_λ(P - I)` given by the displayed case formula and
  `Q f(n) = nμ(f(n-1)-f(n)) + λ(f(n+1)-f(n))`;
* `μ = 0` gives the Poisson process (PPS) generator and kernel;
* for `μ > 0`: `P` is irreducible, of period `2`, recurrent, and the actual
  continuous-time chain built from `P` and an exponential clock array does not
  explode, so `X_t` is defined for every `t ≥ 0`;
* M/M/s: the generator with death rate `min(s,n) μ`, its `Q f` formula, its
  canonical representation, and `s = ∞` giving back M/M/∞.

A common nearest-neighbour generator `bdGen b d` (birth rate `b`, death rate
`d`, `d 0 = 0`) is used for both queues. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-! ### Generic nearest-neighbour generator on `ℕ` -/

/-- `Q(n,n-1) = d n`, `Q(n,n+1) = b n`, `Q(n,n) = -(b n + d n)`, `0` otherwise
(the `n-1` branch is written `m + 1 = n`, so it is absent at `n = 0`). -/
def bdGen (b d : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m + 1 = n then d n else if m = n + 1 then b n else if m = n then -(b n + d n) else 0

theorem bdGen_hasSum_apply (b d : ℕ → ℝ) (hd0 : d 0 = 0) (f : ℕ → ℝ) (n : ℕ) :
    HasSum (fun m => bdGen b d n m * f m) (d n * (f (n - 1) - f n) + b n * (f (n + 1) - f n)) := by
  have hup := hasSum_ite_eq (n + 1) (b n * f (n + 1))
  have hdi := hasSum_ite_eq n (-(b n + d n) * f n)
  cases n with
  | zero =>
    have h := hup.add hdi
    convert h using 1
    · funext m; unfold bdGen
      by_cases h1 : m = 0 + 1
      · subst h1; simp
      · by_cases h2 : m = 0
        · subst h2; simp
        · simp [h1, h2]
    · simp [hd0]; ring
  | succ k =>
    have hdn := hasSum_ite_eq k (d (k + 1) * f k)
    have h := (hup.add hdi).add hdn
    convert h using 1
    · funext m; unfold bdGen
      by_cases h1 : m = k
      · subst h1
        simp [show m ≠ m + 1 + 1 by omega, show m ≠ m + 1 by omega]
      · by_cases h2 : m = k + 1 + 1
        · subst h2
          simp [show k + 1 + 1 + 1 ≠ k + 1 by omega, show k + 1 + 1 ≠ k + 1 by omega,
            show k + 1 + 1 ≠ k by omega]
        · by_cases h3 : m = k + 1
          · subst h3
            simp [show k + 1 + 1 ≠ k + 1 by omega, show k + 1 ≠ k by omega]
          · simp [h1, h2, h3, show ¬ (m + 1 = k + 1) by omega]
    · simp; ring

/-- A nearest-neighbour generator with `b ≥ 0`, `d ≥ 0` is conservative. -/
theorem bdGen_conservative (b d : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 0) :
    (∀ n m, n ≠ m → 0 ≤ bdGen b d n m) ∧ ∀ n, HasSum (bdGen b d n) 0 := by
  refine ⟨fun n m hnm => ?_, fun n => ?_⟩
  · unfold bdGen
    split_ifs with h1 h2 h3
    · exact hd n
    · exact hb n
    · exact absurd h3.symm hnm
    · exact le_rfl
  · have := bdGen_hasSum_apply b d hd0 (fun _ => 1) n
    simpa using this

/-- Rows of the canonical kernel: `p = b/(b+d)`, `q = d/(b+d)`, `r = 0`. -/
theorem bdGen_params (b d : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 0) :
    BirthDeathParams (fun n => b n / (b n + d n)) (fun n => d n / (b n + d n)) (fun _ => 0) := by
  have hpos : ∀ n, 0 < b n + d n := fun n => add_pos_of_pos_of_nonneg (hb n) (hd n)
  refine ⟨fun n => div_nonneg (hb n).le (hpos n).le, fun n => div_nonneg (hd n) (hpos n).le,
    fun _ => le_rfl, fun n => ?_, by simp [hd0]⟩
  rw [add_zero, ← add_div, div_self (hpos n).ne']

/-- Canonical representation `Q = D_λ(P - I)` with `λ = b + d` and the
birth–death kernel `p = b/(b+d)`, `q = d/(b+d)`, `r = 0`. -/
theorem bdGen_canonical (b d : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 ≤ d n) :
    sourceCtmcGenerator (fun n => b n + d n)
      (birthDeathKernel (fun n => b n / (b n + d n)) (fun n => d n / (b n + d n)) (fun _ => 0)) =
      bdGen b d := by
  have hpos : ∀ n, 0 < b n + d n := fun n => add_pos_of_pos_of_nonneg (hb n) (hd n)
  funext n m
  unfold sourceCtmcGenerator bdGen
  rw [birthDeathKernel_cases]
  have hne := (hpos n).ne'
  by_cases h1 : m + 1 = n
  · subst h1
    simp only [show m ≠ m + 1 by omega, show m ≠ m + 1 + 1 by omega, ite_false, sub_zero, ite_true]
    rw [ENNReal.toReal_ofReal (div_nonneg (hd _) (hpos _).le)]
    field_simp
  · by_cases h3 : m = n + 1
    · subst h3
      simp only [show n + 1 + 1 ≠ n by omega, show n + 1 ≠ n by omega, ite_false, sub_zero, ite_true]
      rw [ENNReal.toReal_ofReal (div_nonneg (hb n).le (hpos n).le)]
      field_simp
    · by_cases h2 : m = n
      · subst h2; simp
      · simp [h1, h2, h3]

/-! ### M/M/∞ (immigration–death) -/

/-- Line 2147: `λ(n) = λ + nμ`. -/
def immigrationDeathRate (lam mu : ℝ) (n : ℕ) : ℝ := lam + n * mu

/-- Lines 2148–2149: `P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`. -/
def immigrationDeathKernel (lam mu : ℝ) : ℕ → ℕ → ℝ≥0∞ :=
  birthDeathKernel (fun n => lam / (lam + n * mu)) (fun n => n * mu / (lam + n * mu)) (fun _ => 0)

/-- Lines 2152–2161: the generator of the M/M/∞ queue. -/
def immigrationDeathGenerator (lam mu : ℝ) : ℕ → ℕ → ℝ := bdGen (fun _ => lam) (fun n => n * mu)

/-- Lines 2146–2149: the kernel is stochastic, given by the displayed two-atom
formula (at `n = 0` it is `δ_1`), and the rates are positive. -/
theorem source_immigrationDeath_kernel (lam mu : ℝ) (hl : 0 < lam) (hm : 0 ≤ mu) :
    (∀ n, 0 < immigrationDeathRate lam mu n) ∧
    (∀ n, ∑' m, immigrationDeathKernel lam mu n m = 1) ∧
    (∀ n m, immigrationDeathKernel lam mu n m =
      (if m = n + 1 then ENNReal.ofReal (lam / (lam + n * mu)) else 0) +
      (if m + 1 = n then ENNReal.ofReal (n * mu / (lam + n * mu)) else 0)) ∧
    (∀ m, immigrationDeathKernel lam mu 0 m = if m = 1 then 1 else 0) := by
  have hpar := bdGen_params (fun _ => lam) (fun n : ℕ => n * mu) (fun _ => hl)
    (fun n => by positivity) (by simp)
  refine ⟨fun n => by unfold immigrationDeathRate; positivity,
    (birthDeathKernel_rows_and_measure hpar).1, fun n m => ?_, fun m => ?_⟩
  · unfold immigrationDeathKernel birthDeathKernel
    simp only [ENNReal.ofReal_zero, ite_self, add_zero]
    rw [add_comm]
  · unfold immigrationDeathKernel
    rw [birthDeathKernel_cases]
    by_cases h : m = 1
    · subst h; simp [hl.ne']
    · simp [h, show m ≠ 0 + 1 from h]

/-- Lines 2150–2161: `Q = D_λ(P - I)` is given by the displayed case formula,
and `Q f(n) = nμ(f(n-1)-f(n)) + λ(f(n+1)-f(n))` for every `f : ℕ → ℝ`
(the series has finitely many nonzero terms). -/
theorem source_immigrationDeath_generator (lam mu : ℝ) (hl : 0 < lam) (hm : 0 ≤ mu) :
    sourceCtmcGenerator (immigrationDeathRate lam mu) (immigrationDeathKernel lam mu) =
      immigrationDeathGenerator lam mu ∧
    (∀ n m, immigrationDeathGenerator lam mu n m =
      if m + 1 = n then n * mu else if m = n + 1 then lam else
        if m = n then -(lam + n * mu) else 0) ∧
    (∀ (f : ℕ → ℝ) n, HasSum (fun m => immigrationDeathGenerator lam mu n m * f m)
      (n * mu * (f (n - 1) - f n) + lam * (f (n + 1) - f n))) ∧
    (∀ n, n ≠ 0 → immigrationDeathGenerator lam mu n (n - 1) = n * mu) := by
  refine ⟨?_, fun n m => rfl, fun f n => ?_, fun n hn => ?_⟩
  · exact bdGen_canonical (fun _ => lam) (fun n : ℕ => n * mu) (fun _ => hl) (fun n => by positivity)
  · exact bdGen_hasSum_apply _ _ (by simp) f n
  · unfold immigrationDeathGenerator bdGen; rw [ite_eq_left (by omega)]

/-- Line 2163: the extreme case `μ = 0` is the Poisson process of intensity
`λ`: `Q(x,x+1) = λ = -Q(x,x)`, `P(x,x+1) = 1`. -/
theorem source_immigrationDeath_mu_zero (lam : ℝ) (hl : 0 < lam) :
    (∀ n m, immigrationDeathGenerator lam 0 n m =
      if m = n then -lam else if m = n + 1 then lam else 0) ∧
    (∀ n m, immigrationDeathKernel lam 0 n m = if m = n + 1 then 1 else 0) ∧
    (∀ n, immigrationDeathRate lam 0 n = lam) := by
  refine ⟨fun n m => ?_, fun n m => ?_, fun n => by simp [immigrationDeathRate]⟩
  · unfold immigrationDeathGenerator bdGen
    by_cases h1 : m + 1 = n
    · have h2 : m ≠ n := by omega
      have h3 : m ≠ n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : m = n
      · subst h2; simp
      · simp [h1, h2]
  · unfold immigrationDeathKernel
    rw [birthDeathKernel_cases]
    by_cases h1 : m + 1 = n
    · have h3 : m ≠ n + 1 := by omega
      have h2 : m ≠ n := by omega
      simp [h1, h3, h2]
    · by_cases h2 : m = n
      · subst h2; simp
      · by_cases h3 : m = n + 1
        · subst h3; simp [hl.ne', show n + 1 + 1 ≠ n by omega]
        · simp [h1, h2, h3]

private theorem real_positive_path_iff_local (K : ℕ → ℕ → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (n : ℕ) (a b : ℕ) :
    0 < realKernelPower K n a b ↔ PositiveTransitionSequence K a b n := by
  rw [realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2]
  exact ⟨positive_transition_sequence_of_iterate_pos K n a b, iterate_pos_of_positive_transition_sequence K⟩

/-- Lines 2163–2166, `μ > 0`: the kernel is irreducible, every state has
period `2`, and every state is recurrent. -/
theorem source_immigrationDeath_kernel_classification (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    let p : ℕ → ℝ := fun n => lam / (lam + n * mu)
    let q : ℕ → ℝ := fun n => n * mu / (lam + n * mu)
    let h := bdGen_params (fun _ => lam) (fun n : ℕ => n * mu) (fun _ => hl)
      (fun n => by positivity) (by simp)
    (∀ x y, sourceKernelLeads (immigrationDeathKernel lam mu) x y) ∧
    (∀ x, sourceKernelPeriod (birthDeathRealKernel p q (fun _ => 0)) x = 2) ∧
    (∀ x, sourceStateRecurrent (immigrationDeathKernel lam mu)
      (birthDeathKernel_rows_and_measure h).1 x) := by
  intro p q h
  have hp : ∀ x, 0 < p x := fun x => by simp only [p]; positivity
  have hq : ∀ x, 0 < x → 0 < q x := fun x hx => by
    simp only [q]; have : (0 : ℝ) < x := by exact_mod_cast hx
    positivity
  refine ⟨birthDeath_irreducible hp hq, fun x => ?_, ?_⟩
  · -- period 2: every positive edge changes the parity, and 0 → 1 → 0 is a loop.
    let R := birthDeathRealKernel p q (fun _ => 0)
    obtain ⟨hk, hr⟩ := birthDeathRealKernel_props h
    have edge : ∀ a b, 0 < R a b → (b : ZMod 2) = (a : ZMod 2) + 1 := by
      intro a b hab
      simp only [R, birthDeathRealKernel] at hab
      by_cases h1 : b + 1 = a
      · subst h1; push_cast; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
      · by_cases h3 : b = a + 1
        · subst h3; push_cast; ring
        · simp [h1, h3] at hab
    have edgePos : ∀ a, 0 < R a (a + 1) ∧ 0 < R (a + 1) a := by
      intro a
      simp only [R, birthDeathRealKernel]
      refine ⟨?_, ?_⟩
      · have e1 : ¬ (a + 1 + 1 = a) := by omega
        have e2 : a + 1 ≠ a := by omega
        simp [e1, e2, hp a]
      · have e2 : a ≠ a + 1 := by omega
        have e3 : a ≠ a + 1 + 1 := by omega
        simp [e2, e3, hq (a + 1) (by omega)]
    have two : 2 ∈ PositiveRealReturnTime R x := by
      refine ⟨by decide, (real_positive_path_iff_local R hk hr 2 x x).mpr ?_⟩
      exact ((PositiveTransitionSequence.nil x).snoc (edgePos x).1).snoc (edgePos x).2
    have path {a b n} (hpath : PositiveTransitionSequence R a b n) :
        (b : ZMod 2) = (a : ZMod 2) + n := by
      induction hpath with
      | nil => simp
      | snoc _ he ih => rw [edge _ _ he, ih, Nat.cast_succ, add_assoc]
    have gcd := sourceKernelPeriod_gcd_of_nonempty R x ⟨2, two⟩
    refine Nat.dvd_antisymm ((gcd _).mpr dvd_rfl 2 two) ((gcd _).mp ?_)
    intro n hn
    have hh := path ((real_positive_path_iff_local R hk hr n x x).mp hn.2)
    simpa [ZMod.natCast_eq_zero_iff] using hh
  · -- recurrence by the ratio test: q(x)/p(x) = xμ/λ → ∞.
    have hrat := (birthDeath_ratio_tests h hp hq).1
    apply hrat
    have hρ : ∀ x : ℕ, ENNReal.ofReal (q x) / ENNReal.ofReal (p x) = ENNReal.ofReal (x * mu / lam) := by
      intro x
      rw [← ENNReal.ofReal_div_of_pos (hp x)]
      congr 1
      simp only [p, q]
      have : 0 < lam + x * mu := by positivity
      field_simp
    have ht : Tendsto (fun x : ℕ => ENNReal.ofReal (q x) / ENNReal.ofReal (p x)) atTop (𝓝 ⊤) := by
      simp_rw [hρ]
      refine ENNReal.tendsto_ofReal_atTop.comp ?_
      have : Tendsto (fun x : ℕ => (x : ℝ) * (mu / lam)) atTop atTop :=
        Tendsto.atTop_mul_const (div_pos hm hl) tendsto_natCast_atTop_atTop
      simpa [mul_div_assoc] using this
    rw [ht.liminf_eq]
    exact ENNReal.one_lt_top

/-- Lines 2167–2168: since `P` is recurrent, for the actual continuous-time
chain (embedded chain with kernel `P` and arbitrary initial law, clock array
`A(x,k) ~ Exp(λ + xμ)` i.i.d. and independent of the chain) the explosion
time is infinite almost surely and every time `t ≥ 0` lies in exactly one
holding interval, so `X_t` is defined for every `t`. -/
theorem source_immigrationDeath_nonexplosion {Ω : Type*} [MeasurableSpace Ω]
    (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (C : SourceMarkovProcess Ω ℕ) (hP : C.transition = immigrationDeathKernel lam mu)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (immigrationDeathRate lam mu q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    ∀ᵐ ω ∂C.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞ ∧
      ∀ t : ℝ≥0, ∃! n : ℕ,
        sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) n ≤ t ∧
        (t : ℝ) < sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) (n+1) := by
  have hrec := (source_immigrationDeath_kernel_classification lam mu hl hm).2.2
  have key : ∀ (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1), K = immigrationDeathKernel lam mu →
      ∀ s, sourceStateRecurrent K hK s := by
    intro K hK e; subst e; exact hrec
  exact (nonexpl_full_source_theorem C A hA (immigrationDeathRate lam mu)
    (source_immigrationDeath_kernel lam mu hl hm.le).1 hlaw hiA hZA).2.2
    (Or.inr fun s _ => key C.transition C.transition_row_sum hP s)

/-! ### M/M/s -/

/-- `min(s,n)` as a real number, `s ∈ ℕ ∪ {∞}`. -/
def mmsBusy (s : ℕ∞) (n : ℕ) : ℝ := ((min s (n : ℕ∞)).toNat : ℝ)

/-- Lines 2209–2219: the M/M/s generator. -/
def mmsGenerator (lam mu : ℝ) (s : ℕ∞) : ℕ → ℕ → ℝ := bdGen (fun _ => lam) (fun n => mmsBusy s n * mu)

theorem mmsBusy_nat (s n : ℕ) : mmsBusy s n = (min s n : ℕ) := by
  unfold mmsBusy
  rcases le_total s n with h | h
  · rw [min_eq_left (by exact_mod_cast h : (s : ℕ∞) ≤ n), min_eq_left h, ENat.toNat_natCast]
  · rw [min_eq_right (by exact_mod_cast h : (n : ℕ∞) ≤ s), min_eq_right h, ENat.toNat_natCast]

/-- Lines 2201–2219: the M/M/s generator has the displayed case formula, is a
conservative generator, has `Q f(n) = min(s,n)μ(f(n-1)-f(n)) + λ(f(n+1)-f(n))`,
and its canonical representation is `λ(n) = λ + min(s,n)μ` with the
birth–death kernel `λ/(λ+min(s,n)μ) δ_{n+1} + min(s,n)μ/(λ+min(s,n)μ) δ_{n-1}`:
`n` clients give birth rate `λ` and death rate `min(s,n)μ`. -/
theorem source_mms_generator (lam mu : ℝ) (hl : 0 < lam) (hm : 0 ≤ mu) (s : ℕ∞) :
    (∀ n m, mmsGenerator lam mu s n m =
      if m + 1 = n then mmsBusy s n * mu else if m = n + 1 then lam else
        if m = n then -(lam + mmsBusy s n * mu) else 0) ∧
    (∀ n : ℕ, ∀ k : ℕ, s = k → mmsBusy s n = (min k n : ℕ)) ∧
    ((∀ n m, n ≠ m → 0 ≤ mmsGenerator lam mu s n m) ∧ ∀ n, HasSum (mmsGenerator lam mu s n) 0) ∧
    (∀ (f : ℕ → ℝ) n, HasSum (fun m => mmsGenerator lam mu s n m * f m)
      (mmsBusy s n * mu * (f (n - 1) - f n) + lam * (f (n + 1) - f n))) ∧
    sourceCtmcGenerator (fun n => lam + mmsBusy s n * mu)
      (birthDeathKernel (fun n => lam / (lam + mmsBusy s n * mu))
        (fun n => mmsBusy s n * mu / (lam + mmsBusy s n * mu)) (fun _ => 0)) =
      mmsGenerator lam mu s ∧
    BirthDeathParams (fun n => lam / (lam + mmsBusy s n * mu))
        (fun n => mmsBusy s n * mu / (lam + mmsBusy s n * mu)) (fun _ => 0) := by
  have hb0 : ∀ n, 0 ≤ mmsBusy s n * mu := fun n => mul_nonneg (Nat.cast_nonneg _) hm
  have hd0 : mmsBusy s 0 * mu = 0 := by simp [mmsBusy]
  refine ⟨fun n m => rfl, fun n k hk => by rw [hk, mmsBusy_nat], ?_, fun f n => ?_, ?_, ?_⟩
  · exact bdGen_conservative _ _ (fun _ => hl.le) hb0 hd0
  · exact bdGen_hasSum_apply _ _ hd0 f n
  · exact bdGen_canonical (fun _ => lam) (fun n => mmsBusy s n * mu) (fun _ => hl) hb0
  · exact bdGen_params (fun _ => lam) (fun n => mmsBusy s n * mu) (fun _ => hl) hb0 hd0

/-- Line 2220: the case `s = ∞` is the M/M/∞ queue. -/
theorem source_mms_infinity (lam mu : ℝ) :
    mmsGenerator lam mu ⊤ = immigrationDeathGenerator lam mu := by
  funext n m
  simp [mmsGenerator, immigrationDeathGenerator, mmsBusy]

end ProSto.Poisson
