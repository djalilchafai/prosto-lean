import ProSto.Poisson.SourceCtmcThreeDescriptions
import ProSto.Poisson.SourceCtmcSemigroupKolmogorov
import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.SourceRecurrentReachability

/-! ch-poisson.tex 1956–1963 (synthèse): reduction to the embedded chain, recurrence/transience
inherited from `P`, invariant measures and `μQ = 0`, with the footnote on the embedded chain.

Model: the accepted original construction `SourceCtmcOriginalConstruction` (embedded chain `Z`
with kernel `P`, independent exponential clocks of rates `λ > 0` POSSIBLY UNBOUNDED, standing
non-explosion). `P_t` is the transition kernel of the actual chain: the minimal kernel
`P̄_t = ctmcMinKernel λ P t` at every state, equal to `ℙ(X_t = y | X_0 = x)` at every state charged
by `ν` (accepted). Measures on `E` are `μ : E → ℝ≥0` (finite entries); `μP_t = μ` means
`∑_x μ(x)P_t(x,y) = μ(y)` for all `y` (sums in `[0,∞]`); `μQ = 0` means that for every `y` the
signed series `∑_x μ(x)Q(x,y)` is summable with sum `0`.

Main results (no rate bound anywhere):
* `μP_t = μ ∀t ≥ 0 ⇒ μQ = 0` for every `μ` with finite entries (forward integral equation and
  Tonelli);
* if `μ` is finite and there is no explosion from the states charged by `μ`, then
  `μQ = 0 ⇒ μP_t = μ ∀t` (the last-jump recursion shows `μP̄_t ≤ μ` for every excessive `μ`;
  mass conservation then forces equality);
* finite `E`: equivalence for every `μ ≥ 0`, also in the form `μe^{tQ} = μ ⟺ μQ = 0`;
* footnote: `μQ = 0 ⟺ (λμ)P = λμ`, `= μP = μ` when `λ` is constant, and a two-state
  counterexample when `λ` is not constant;
* recurrence/transience of `x` for `P` ⟺ the continuous-time chain started at `x` is a.s. at `x`
  at arbitrarily large times / eventually leaves `x` forever (pathwise via `X_t = Z_n` on
  `[T_n, T_{n+1})`). -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E]
variable (lam : E → ℝ) (K : E → E → ℝ≥0∞)

/-- `H_y(t) = ∫_{(0,t]} e^{-λ(y)(t-u)} du`. -/
def ctmcHoldInt (y : E) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc 0 t, ENNReal.ofReal (Real.exp (-(lam y * (t - u))))

theorem ctmcHoldInt_mul {y : E} (hl : 0 < lam y) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (lam y) * ctmcHoldInt lam y t = ENNReal.ofReal (1 - Real.exp (-(lam y * t))) := by
  rw [ctmcHoldInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_exponentialPDF_Ioc hl ht, lintegral_Ioc_reflect _ t]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [sub_sub_cancel, exponentialPDF_of_nonneg hu.1.le, ENNReal.ofReal_mul hl.le]

theorem ctmcLastWeight_shift_measurable (z y : E) (t : ℝ) :
    Measurable (fun u => ctmcLastWeight lam K z y (t - u)) :=
  (ctmcLastWeight_measurable lam K z y).comp (measurable_const.sub measurable_id)

/-- Integrating an incoming flux against the last-jump weight. -/
theorem ctmc_flux_integral (b : E → ℝ≥0∞) (y : E) (t : ℝ) :
    ∫⁻ u in Ioc 0 t, ∑' z, b z * ctmcLastWeight lam K z y (t - u) =
      (∑' z, b z * ENNReal.ofReal (lam z) * K z y) * ctmcHoldInt lam y t := by
  unfold ctmcLastWeight ctmcHoldInt
  simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
  exact lintegral_const_mul _
    (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)).neg).ennreal_ofReal

theorem ctmc_weighted_term_zero (μ : E → ℝ≥0∞) (t : ℝ) (y : E) :
    ∑' x, μ x * ctmcMinTerm lam K 0 t x y = μ y * ENNReal.ofReal (Real.exp (-(lam y * t))) := by
  rw [tsum_eq_single y (fun x hx => by simp [ctmcMinTerm_zero, hx])]
  simp [ctmcMinTerm_zero]

variable (hlam : ∀ x, 0 < lam x)
include hlam

/-- `μP^{(n+1)}_t` through the last-jump recursion. -/
theorem ctmc_weighted_term_succ (μ : E → ℝ≥0∞) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    ∑' x, μ x * ctmcMinTerm lam K (n + 1) t x y =
      ∫⁻ u in Ioc 0 t, ∑' z, (∑' x, μ x * ctmcMinTerm lam K n u x z) *
        ctmcLastWeight lam K z y (t - u) := by
  have hm : ∀ x, Measurable (fun u => ∑' z, ctmcMinTerm lam K n u x z *
      ctmcLastWeight lam K z y (t - u)) := fun x => Measurable.ennreal_tsum fun z =>
    (ctmcMinTerm_measurable lam K n x z).mul (ctmcLastWeight_shift_measurable lam K z y t)
  simp_rw [ctmcMinTerm_last lam K hlam n t ht, ← lintegral_const_mul _ (hm _)]
  rw [← lintegral_tsum (fun x => ((hm x).const_mul _).aemeasurable)]
  congr 1
  funext u
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1
  funext z
  rw [← ENNReal.tsum_mul_right]
  congr 1
  funext x
  ring

/-- `μP̄_t` through the forward (last-jump) integral equation. -/
theorem ctmc_weighted_kernel_forward (μ : E → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    ∑' x, μ x * ctmcMinKernel lam K t x y =
      μ y * ENNReal.ofReal (Real.exp (-(lam y * t))) +
      ∫⁻ u in Ioc 0 t, ∑' z, (∑' x, μ x * ctmcMinKernel lam K u x z) *
        ctmcLastWeight lam K z y (t - u) := by
  have hm : ∀ x, Measurable (fun u => ∑' z, ctmcMinKernel lam K u x z *
      ctmcLastWeight lam K z y (t - u)) := fun x => Measurable.ennreal_tsum fun z =>
    (ctmcMinKernel_measurable lam K x z).mul (ctmcLastWeight_shift_measurable lam K z y t)
  simp_rw [ctmcMinKernel_forward_integral lam K hlam ht, mul_add]
  rw [ENNReal.tsum_add, ctmc_weighted_term_zero]
  congr 1
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_tsum (fun x => ((hm x).const_mul _).aemeasurable)]
  congr 1
  funext u
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1
  funext z
  rw [← ENNReal.tsum_mul_right]
  congr 1
  funext x
  ring

theorem ctmc_hold_balance {y : E} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(lam y * t))) + ENNReal.ofReal (lam y) * ctmcHoldInt lam y t = 1 := by
  rw [ctmcHoldInt_mul lam (hlam y) ht, ← ENNReal.ofReal_add (Real.exp_pos _).le, add_sub_cancel,
    ENNReal.ofReal_one]
  have : lam y * t ≥ 0 := mul_nonneg (hlam y).le ht
  rw [sub_nonneg, Real.exp_le_one_iff]; linarith

/-- Excessive measures: if `∑_z μ(z)λ(z)P(z,y) ≤ μ(y)λ(y)` for every `y` (i.e. `μQ ≤ 0`), then
`μP̄_t ≤ μ` for every `t ≥ 0`. No finiteness, no rate bound. -/
theorem ctmc_excessive_of_flux_le (μ : E → ℝ≥0∞)
    (hflux : ∀ y, ∑' z, μ z * ENNReal.ofReal (lam z) * K z y ≤ μ y * ENNReal.ofReal (lam y)) :
    ∀ t, 0 ≤ t → ∀ y, ∑' x, μ x * ctmcMinKernel lam K t x y ≤ μ y := by
  have key : ∀ N : ℕ, ∀ t, 0 ≤ t → ∀ y,
      ∑ n ∈ Finset.range N, ∑' x, μ x * ctmcMinTerm lam K n t x y ≤ μ y := by
    intro N
    induction N with
    | zero => intro t _ y; simp
    | succ N ih =>
      intro t ht y
      rw [Finset.sum_range_succ', ctmc_weighted_term_zero]
      simp_rw [ctmc_weighted_term_succ lam K hlam μ _ ht]
      have hmeas : ∀ n, Measurable (fun u => ∑' z, (∑' x, μ x * ctmcMinTerm lam K n u x z) *
          ctmcLastWeight lam K z y (t - u)) := fun n => Measurable.ennreal_tsum fun z =>
        (Measurable.ennreal_tsum fun x => measurable_const.mul
          (ctmcMinTerm_measurable lam K n x z)).mul (ctmcLastWeight_shift_measurable lam K z y t)
      rw [← lintegral_finset_sum _ (fun n _ => hmeas n)]
      have hle : ∫⁻ u in Ioc 0 t, ∑ n ∈ Finset.range N, ∑' z,
          (∑' x, μ x * ctmcMinTerm lam K n u x z) * ctmcLastWeight lam K z y (t - u) ≤
          ∫⁻ u in Ioc 0 t, ∑' z, μ z * ctmcLastWeight lam K z y (t - u) := by
        refine setLIntegral_mono (Measurable.ennreal_tsum fun z => measurable_const.mul
          (ctmcLastWeight_shift_measurable lam K z y t)) fun u hu => ?_
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (ih u hu.1.le z) _
      rw [ctmc_flux_integral] at hle
      calc _ ≤ (∑' z, μ z * ENNReal.ofReal (lam z) * K z y) * ctmcHoldInt lam y t +
            μ y * ENNReal.ofReal (Real.exp (-(lam y * t))) := add_le_add_left hle _
        _ ≤ μ y * ENNReal.ofReal (lam y) * ctmcHoldInt lam y t +
            μ y * ENNReal.ofReal (Real.exp (-(lam y * t))) :=
          add_le_add_left (mul_le_mul_left (hflux y) _) _
        _ = μ y * (ENNReal.ofReal (Real.exp (-(lam y * t))) +
            ENNReal.ofReal (lam y) * ctmcHoldInt lam y t) := by ring
        _ = μ y := by rw [ctmc_hold_balance lam hlam ht, mul_one]
  intro t ht y
  unfold ctmcMinKernel
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => key N t ht y

/-- Invariance forces the balance (flux) identity `∑_z μ(z)λ(z)P(z,y) = μ(y)λ(y)`, i.e. `μQ = 0`,
for every measure with finite entries. No total-mass condition, no non-explosion, no rate bound. -/
theorem ctmc_flux_of_invariant (μ : E → ℝ≥0∞) (hμ : ∀ y, μ y ≠ ⊤)
    (hinv : ∀ t, 0 ≤ t → ∀ y, ∑' x, μ x * ctmcMinKernel lam K t x y = μ y) (y : E) :
    ∑' z, μ z * ENNReal.ofReal (lam z) * K z y = μ y * ENNReal.ofReal (lam y) := by
  have h1 := ctmc_weighted_kernel_forward lam K hlam μ zero_le_one y
  rw [hinv 1 zero_le_one y] at h1
  have hcongr : ∫⁻ u in Ioc 0 1, ∑' z, (∑' x, μ x * ctmcMinKernel lam K u x z) *
      ctmcLastWeight lam K z y (1 - u) =
      ∫⁻ u in Ioc 0 1, ∑' z, μ z * ctmcLastWeight lam K z y (1 - u) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp_rw [hinv u hu.1.le]
  rw [hcongr, ctmc_flux_integral] at h1
  set F := ∑' z, μ z * ENNReal.ofReal (lam z) * K z y
  set c := ENNReal.ofReal (Real.exp (-(lam y * 1)))
  set d := ENNReal.ofReal (lam y) * ctmcHoldInt lam y 1
  have hbal : c + d = 1 := ctmc_hold_balance lam hlam zero_le_one
  have hd : d = ENNReal.ofReal (1 - Real.exp (-(lam y * 1))) := ctmcHoldInt_mul lam (hlam y) zero_le_one
  have hd0 : d ≠ 0 := by
    rw [hd, ENNReal.ofReal_ne_zero_iff, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    linarith [hlam y]
  have hdtop : d ≠ ⊤ := by rw [hd]; exact ENNReal.ofReal_ne_top
  have hl := ENNReal.ofReal_ne_top (r := lam y)
  -- multiply h1 by λ(y)
  have h2 : ENNReal.ofReal (lam y) * μ y * c + ENNReal.ofReal (lam y) * μ y * d =
      ENNReal.ofReal (lam y) * μ y * c + F * d := by
    have e1 : ENNReal.ofReal (lam y) * μ y * c + ENNReal.ofReal (lam y) * μ y * d =
        ENNReal.ofReal (lam y) * μ y := by rw [← mul_add, hbal, mul_one]
    rw [e1]
    calc ENNReal.ofReal (lam y) * μ y = ENNReal.ofReal (lam y) * (μ y * c + F * ctmcHoldInt lam y 1) := by
          rw [← h1]
      _ = _ := by simp only [d]; ring
  have hfin : ENNReal.ofReal (lam y) * μ y * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hl (hμ y)) ENNReal.ofReal_ne_top
  have h3 := (ENNReal.add_right_inj hfin).mp h2
  have h4 := (ENNReal.mul_left_inj hd0 hdtop).mp h3
  rw [← h4, mul_comm]

/-- Analytic form of «μ finie invariante ⟺ μQ = 0»: for a finite measure `μ` and rows of the
minimal kernel of mass one at every state charged by `μ` (no explosion from `μ`). -/
theorem ctmc_invariant_iff_flux (μ : E → ℝ≥0∞) (hfin : ∑' x, μ x ≠ ⊤)
    (honest : ∀ x, μ x ≠ 0 → ∀ t, 0 ≤ t → ∑' y, ctmcMinKernel lam K t x y = 1) :
    (∀ t, 0 ≤ t → ∀ y, ∑' x, μ x * ctmcMinKernel lam K t x y = μ y) ↔
      ∀ y, ∑' z, μ z * ENNReal.ofReal (lam z) * K z y = μ y * ENNReal.ofReal (lam y) := by
  constructor
  · exact fun h => ctmc_flux_of_invariant lam K hlam μ (fun y => ENNReal.ne_top_of_tsum_ne_top hfin y) h
  · intro hflux t ht
    have hle := ctmc_excessive_of_flux_le lam K hlam μ (fun y => (hflux y).le) t ht
    have hmass : ∑' y, ∑' x, μ x * ctmcMinKernel lam K t x y = ∑' x, μ x := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun x => ?_
      rw [ENNReal.tsum_mul_left]
      by_cases hx : μ x = 0
      · simp [hx]
      · rw [honest x hx t ht, mul_one]
    intro y
    by_contra hne
    have hlt : ∑' x, μ x * ctmcMinKernel lam K t x y < μ y := lt_of_le_of_ne (hle y) hne
    have := ENNReal.tsum_lt_tsum (f := fun y => ∑' x, μ x * ctmcMinKernel lam K t x y)
      (hmass ▸ hfin) hle hlt
    rw [hmass] at this
    exact lt_irrefl _ this


omit hlam

/-- The balance identity `∑_z μ(z)λ(z)P(z,y) = μ(y)λ(y)` is exactly `(μQ)(y) = 0`, i.e. the
signed series `∑_x μ(x)Q(x,y)` is summable with sum `0`. -/
theorem ctmc_flux_iff_hasSum (μ : E → ℝ≥0) (hlam : ∀ x, 0 < lam x) (hK : ∀ x y, K x y ≠ ⊤) (y : E) :
    (∑' z, (μ z : ℝ≥0∞) * ENNReal.ofReal (lam z) * K z y = μ y * ENNReal.ofReal (lam y)) ↔
      HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0 := by
  set a : E → ℝ := fun x => (μ x : ℝ) * lam x * (K x y).toReal with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x =>
    mul_nonneg (mul_nonneg (μ x).coe_nonneg (hlam x).le) ENNReal.toReal_nonneg
  have hofa : ∀ x, ENNReal.ofReal (a x) = (μ x : ℝ≥0∞) * ENNReal.ofReal (lam x) * K x y := by
    intro x
    simp only [ha]
    rw [ENNReal.ofReal_mul (mul_nonneg (μ x).coe_nonneg (hlam x).le),
      ENNReal.ofReal_mul (μ x).coe_nonneg, ENNReal.ofReal_toReal (hK x y), ENNReal.ofReal_coe_nnreal]
  have hsplit : (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) =
      fun x => a x - (if x = y then (μ y : ℝ) * lam y else 0) := by
    funext x
    unfold sourceCtmcGenerator
    by_cases hxy : x = y
    · subst hxy; simp [ha]; ring
    · simp [ha, hxy, Ne.symm hxy]; ring
  have hval : ENNReal.ofReal ((μ y : ℝ) * lam y) = μ y * ENNReal.ofReal (lam y) := by
    rw [ENNReal.ofReal_mul (μ y).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hsplit]
  constructor
  · intro h
    have hne : ∑' z, ENNReal.ofReal (a z) ≠ ⊤ := by
      simp_rw [hofa]; rw [h]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hsumm : Summable a := by
      have := ENNReal.summable_toReal hne
      simpa [ENNReal.toReal_ofReal (ha0 _)] using this
    have hsum : ∑' z, a z = (μ y : ℝ) * lam y := by
      have h' : ∑' z, ENNReal.ofReal (a z) = ENNReal.ofReal ((μ y : ℝ) * lam y) := by
        simp_rw [hofa]; rw [h, hval]
      rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsumm] at h'
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha0)
        (mul_nonneg (μ y).coe_nonneg (hlam y).le)).mp h'
    have hs := hsumm.hasSum
    rw [hsum] at hs
    simpa using hs.sub (hasSum_ite_eq y ((μ y : ℝ) * lam y))
  · intro h
    have hs : HasSum a ((μ y : ℝ) * lam y) := by
      simpa using h.add (hasSum_ite_eq y ((μ y : ℝ) * lam y))
    rw [← hval, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg ha0 hs.summable]
    simp_rw [hofa]

/-! ### Endpoints for the actual chain -/

section Endpoints
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

/-- On a finite state space, for every positive rates, stochastic kernel and state `x`, there is
an original construction (non-explosive, by finiteness) started at `x`. -/
theorem ctmc_finite_point_start [Finite E] (lam : E → ℝ) (K : E → E → ℝ≥0∞)
    (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    ∃ D : SourceCtmcOriginalConstruction ((ℕ → E) × (E × ℕ → ℝ)) E,
      D.rate = lam ∧ D.chain.transition = K ∧
        D.chain.initialLaw = fun w => if w = x then 1 else 0 := by
  obtain ⟨S, A, hSν, hSK, hA, hlaw, hiA, hZA, -⟩ :=
    source_ctmc_construction_from_rate_kernel K hK lam hlam (fun w => if w = x then 1 else 0)
      (by simp)
  have hne := source_ctmc_finite_state_nonexplosion S A hA lam hlam hlaw hiA hZA
  exact ⟨⟨S, A, hA, lam, hlam, hlaw, hiA, hZA, hne⟩, rfl, hSK, hSν⟩

/-- On a finite state space the minimal kernel has rows of mass one at every state. -/
theorem ctmc_finite_minKernel_row_sum [Finite E] (lam : E → ℝ) (K : E → E → ℝ≥0∞)
    (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y = 1) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ∑' y, ctmcMinKernel lam K t x y = 1 := by
  obtain ⟨D, hr, hDK, hDν⟩ := ctmc_finite_point_start lam K hlam hK x
  have h := (source_ctmc_unbounded_markov_semigroup D).2.2.2.1 ⟨t, ht⟩ x (by simp [hDν])
  rw [hr, hDK] at h
  exact h

/-- ch-poisson.tex 1959–1963 and table row «μ invariante ssi μP_t = μ», direction `⇒` of
«μ invariante ⟺ μQ = 0»: if `μ` (finite entries, total mass arbitrary) satisfies
`μP_t = μ` for every `t ≥ 0`, then `μQ = 0`: for every `y` the signed series `∑_x μ(x)Q(x,y)` is
summable with sum `0`. No total-mass or non-explosion hypothesis, no rate bound. -/
theorem source_ctmc_invariant_imp_generator_zero (C : SourceCtmcOriginalConstruction Ω E)
    (μ : E → ℝ≥0)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ y,
      ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y = μ y) :
    ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0 := by
  have hKtop : ∀ x y, C.chain.transition x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← C.chain.transition_row_sum x]; exact ENNReal.le_tsum y)
  intro y
  exact (ctmc_flux_iff_hasSum C.rate C.chain.transition μ C.rate_pos hKtop y).mp
    (ctmc_flux_of_invariant C.rate C.chain.transition C.rate_pos (fun x => (μ x : ℝ≥0∞))
      (fun _ => ENNReal.coe_ne_top) hinv y)

/-- ch-poisson.tex 1961–1963, «Lorsqu'il n'y a pas explosion et que μ est finie, ceci est
équivalent à μQ = 0», analytic form: for a finite measure `μ` (`∑ μ < ∞`) and no explosion from
the states charged by `μ` (rows of `P_t` of mass one there),
`(∀ t ≥ 0, μP_t = μ) ⟺ μQ = 0`. No rate bound. -/
theorem source_ctmc_invariant_iff_generator_zero (C : SourceCtmcOriginalConstruction Ω E)
    (μ : E → ℝ≥0) (hfin : Summable (fun x => (μ x : ℝ)))
    (honest : ∀ x, μ x ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      ∑' y, ctmcMinKernel C.rate C.chain.transition t x y = 1) :
    (∀ t : ℝ, 0 ≤ t → ∀ y,
      ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y = μ y) ↔
      ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0 := by
  have hKtop : ∀ x y, C.chain.transition x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← C.chain.transition_row_sum x]; exact ENNReal.le_tsum y)
  have hfin' : ∑' x, (μ x : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hfin)
  rw [ctmc_invariant_iff_flux C.rate C.chain.transition C.rate_pos (fun x => (μ x : ℝ≥0∞)) hfin'
    (fun x hx => honest x (by exact_mod_cast hx))]
  exact forall_congr' fun y => ctmc_flux_iff_hasSum C.rate C.chain.transition μ C.rate_pos hKtop y

/-- ch-poisson.tex 1958–1963 (claim `finite-invariant-CTMC-iff-Qzero`), written with the
conditional probabilities `P_t(x,y) = ℙ(X_t = y | X_0 = x)` of the actual non-explosive chain:
for every finite measure `μ` charging only states charged by the initial law `ν` (so that no
explosion occurs from `μ` and `P_t(x,·)` is defined `μ`-a.e.),
`(∀ t ≥ 0, ∑_x μ(x)P_t(x,y) = μ(y) for all y) ⟺ μQ = 0`. No rate bound. -/
theorem source_ctmc_finite_invariant_iff_generator_zero (C : SourceCtmcOriginalConstruction Ω E)
    (μ : E → ℝ≥0) (hfin : Summable (fun x => (μ x : ℝ)))
    (hcharged : ∀ x, μ x ≠ 0 → C.chain.initialLaw x ≠ 0) :
    (∀ (t : ℝ≥0) (y : E), ∑' x, (μ x : ℝ≥0∞) * C.transitionKernel t x y = μ y) ↔
      ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0 := by
  have hrow : ∀ (t : ℝ≥0) x y, (μ x : ℝ≥0∞) * C.transitionKernel t x y =
      (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y := by
    intro t x y
    by_cases hx : μ x = 0
    · simp [hx]
    · rw [(source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω) C).1 t x y (hcharged x hx)]
  have honest : ∀ x, μ x ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      ∑' y, ctmcMinKernel C.rate C.chain.transition t x y = 1 := fun x hx t ht =>
    (source_ctmc_unbounded_markov_semigroup C).2.2.2.1 ⟨t, ht⟩ x (hcharged x hx)
  rw [← source_ctmc_invariant_iff_generator_zero C μ hfin honest]
  simp_rw [hrow]
  exact ⟨fun h t ht y => h ⟨t, ht⟩ y, fun h t y => h t t.2 y⟩

/-- Same equivalence with «pas d'explosion» read state by state: for every state `x` charged by
`μ` there is a non-explosive original construction `D` (any probability space) with the same
rates and jump kernel started from a law charging `x` (i.e. `ℙ_x(T_∞ = ∞) = 1`). -/
theorem source_ctmc_invariant_iff_generator_zero_of_pointwise_nonexplosion
    {Ω' : Type*} [MeasurableSpace Ω'] (C : SourceCtmcOriginalConstruction Ω E)
    (μ : E → ℝ≥0) (hfin : Summable (fun x => (μ x : ℝ)))
    (hne : ∀ x, μ x ≠ 0 → ∃ D : SourceCtmcOriginalConstruction Ω' E,
      D.rate = C.rate ∧ D.chain.transition = C.chain.transition ∧ D.chain.initialLaw x ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → ∀ y,
      ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y = μ y) ↔
      ∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0 := by
  refine source_ctmc_invariant_iff_generator_zero C μ hfin fun x hx t ht => ?_
  obtain ⟨D, hr, hK, hD⟩ := hne x hx
  have h := (source_ctmc_unbounded_markov_semigroup D).2.2.2.1 ⟨t, ht⟩ x hD
  rw [hr, hK] at h
  exact h

/-- Finite state space, raw form: for every positive rates and stochastic kernel and every
measure `μ ≥ 0` on `E` (finite `E`: no further hypothesis, non-explosion is automatic),
`(∀ t ≥ 0, μP_t = μ) ⟺ μQ = 0`. -/
theorem source_ctmc_finite_state_invariant_iff_raw [Finite E] (lam : E → ℝ) (K : E → E → ℝ≥0∞)
    (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y = 1) (μ : E → ℝ≥0) :
    (∀ t : ℝ, 0 ≤ t → ∀ y, ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel lam K t x y = μ y) ↔
      ∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0 := by
  have hKtop : ∀ x y, K x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hK x]; exact ENNReal.le_tsum y)
  have := Fintype.ofFinite E
  have hfin' : ∑' x, (μ x : ℝ≥0∞) ≠ ⊤ := by
    rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top
  rw [ctmc_invariant_iff_flux lam K hlam (fun x => (μ x : ℝ≥0∞)) hfin'
    (fun x _ t ht => ctmc_finite_minKernel_row_sum lam K hlam hK x ht)]
  exact forall_congr' fun y => ctmc_flux_iff_hasSum lam K μ hlam hKtop y

/-- Finite state space, matrix-exponential form (lines 1912–1913 and 1961–1963): for every
state `x` (charged or not), `P_t(x,y) = (e^{tQ})(x,y)`, and for every `μ ≥ 0`,
`(∀ t ≥ 0, μ e^{tQ} = μ) ⟺ μQ = 0` (row vector times matrix). -/
theorem source_ctmc_finite_state_invariant_iff_exp [Fintype E]
    (C : SourceCtmcOriginalConstruction Ω E) (μ : E → ℝ≥0) :
    (∀ t : ℝ, 0 ≤ t → ∀ x y, (ctmcMinKernel C.rate C.chain.transition t x y).toReal =
      NormedSpace.exp (t • Matrix.of C.generator) x y) ∧
    ((∀ t : ℝ, 0 ≤ t → Matrix.vecMul (fun x => (μ x : ℝ)) (NormedSpace.exp (t • Matrix.of C.generator)) =
        fun x => (μ x : ℝ)) ↔
      Matrix.vecMul (fun x => (μ x : ℝ)) (Matrix.of C.generator) = 0) := by
  have hexp : ∀ t : ℝ, 0 ≤ t → ∀ x y, (ctmcMinKernel C.rate C.chain.transition t x y).toReal =
      NormedSpace.exp (t • Matrix.of C.generator) x y := by
    intro t ht x y
    obtain ⟨D, hr, hDK, hDν⟩ := ctmc_finite_point_start C.rate C.chain.transition C.rate_pos
      C.chain.transition_row_sum x
    have hx : D.chain.initialLaw x ≠ 0 := by simp [hDν]
    have h1 := source_ctmc_finite_matrix_exponential_actual D ⟨t, ht⟩ x y hx
    rw [(source_ctmc_unbounded_transition_kernel_eq_minimal (Ω' := Ω) D).1 ⟨t, ht⟩ x y hx, hr, hDK]
      at h1
    have hQ : D.generator = C.generator := by
      unfold SourceCtmcOriginalConstruction.generator; rw [hr, hDK]
    rw [hQ] at h1
    exact h1
  refine ⟨hexp, ?_⟩
  have hKtop : ∀ x y, C.chain.transition x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← C.chain.transition_row_sum x]; exact ENNReal.le_tsum y)
  -- the ENNReal invariance equals the real one
  have hinv_iff : ∀ t : ℝ, 0 ≤ t → ((∀ y, ∑' x, (μ x : ℝ≥0∞) *
      ctmcMinKernel C.rate C.chain.transition t x y = μ y) ↔
      Matrix.vecMul (fun x => (μ x : ℝ)) (NormedSpace.exp (t • Matrix.of C.generator)) =
        fun x => (μ x : ℝ)) := by
    intro t ht
    rw [funext_iff]
    refine forall_congr' fun y => ?_
    have hfin : ∀ x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y ≠ ⊤ :=
      fun x => ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ctmcMinKernel_ne_top C.rate C.chain.transition C.rate_pos
          (fun x => (C.chain.transition_row_sum x).le) ht x y)
    have hsum : (∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y).toReal =
        Matrix.vecMul (fun x => (μ x : ℝ)) (NormedSpace.exp (t • Matrix.of C.generator)) y := by
      rw [tsum_fintype, ENNReal.toReal_sum (fun x _ => hfin x)]
      simp only [Matrix.vecMul, dotProduct, ENNReal.toReal_mul, ENNReal.coe_toReal, hexp t ht]
    rw [← hsum]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have hne : ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel C.rate C.chain.transition t x y ≠ ⊤ := by
        rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun x _ => hfin x
      rw [← ENNReal.ofReal_toReal hne, h, ENNReal.ofReal_coe_nnreal]
  have hQ_iff : (∀ y, HasSum (fun x => (μ x : ℝ) * C.generator x y) 0) ↔
      Matrix.vecMul (fun x => (μ x : ℝ)) (Matrix.of C.generator) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun y => ?_
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    constructor
    · intro h; rw [← h.tsum_eq, tsum_fintype]
    · intro h; rw [← h]; exact hasSum_fintype _
  rw [← hQ_iff]
  refine Iff.trans ?_ (source_ctmc_finite_state_invariant_iff_raw C.rate C.chain.transition C.rate_pos
    C.chain.transition_row_sum μ)
  exact ⟨fun h t ht => (hinv_iff t ht).mpr (h t ht), fun h t ht => (hinv_iff t ht).mp (h t ht)⟩

end Endpoints
/-! ### Footnote: invariance for `X` versus invariance for the embedded chain -/

/-- Footnote of line 1959 («À ne pas confondre avec l'invariance pour la chaîne incluse lorsque
`λ` n'est pas constante»): `μQ = 0` iff the measure `λμ` (not `μ`) is invariant for the jump
kernel `P`; when `λ ≡ c` is constant, `μQ = 0` iff `μ` itself is invariant for `P`. -/
theorem source_ctmc_invariance_vs_embedded (lam : E → ℝ) (K : E → E → ℝ≥0∞)
    (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y = 1) (μ : E → ℝ≥0) :
    ((∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0) ↔
      ∀ y, ∑' x, ((μ x : ℝ≥0∞) * ENNReal.ofReal (lam x)) * K x y =
        (μ y : ℝ≥0∞) * ENNReal.ofReal (lam y)) ∧
    (∀ c : ℝ, (∀ x, lam x = c) →
      ((∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0) ↔
        ∀ y, ∑' x, (μ x : ℝ≥0∞) * K x y = μ y)) := by
  have hKtop : ∀ x y, K x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hK x]; exact ENNReal.le_tsum y)
  have h1 : (∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0) ↔
      ∀ y, ∑' x, ((μ x : ℝ≥0∞) * ENNReal.ofReal (lam x)) * K x y =
        (μ y : ℝ≥0∞) * ENNReal.ofReal (lam y) :=
    forall_congr' fun y => (ctmc_flux_iff_hasSum lam K μ hlam hKtop y).symm
  refine ⟨h1, fun c hc => ?_⟩
  rw [h1]
  refine forall_congr' fun y => ?_
  have hcpos : 0 < c := hc y ▸ hlam y
  simp_rw [hc]
  have hc0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hcpos
  rw [show (fun x => (μ x : ℝ≥0∞) * ENNReal.ofReal c * K x y) =
      fun x => ((μ x : ℝ≥0∞) * K x y) * ENNReal.ofReal c from funext fun x => by ring,
    ENNReal.tsum_mul_right]
  exact ENNReal.mul_left_inj hc0 ENNReal.ofReal_ne_top

/-- Footnote of line 1959, counterexample when `λ` is not constant: on `E = {true, false}` with
`P(x,y) = 1_{x ≠ y}` and `λ(true) = 1`, `λ(false) = 2`, the uniform measure `μ ≡ 1` is invariant
for the embedded chain (`μP = μ`) but `μQ ≠ 0`, hence (finite state space) `μP_t ≠ μ` for some
`t ≥ 0`: it is not invariant for the continuous-time chain. -/
theorem source_ctmc_embedded_invariance_counterexample :
    let K : Bool → Bool → ℝ≥0∞ := fun x y => if x = y then 0 else 1
    let lam : Bool → ℝ := fun b => if b then 1 else 2
    let μ : Bool → ℝ≥0 := fun _ => 1
    (∀ x, 0 < lam x) ∧ (∀ x, ∑' y, K x y = 1) ∧
    (∀ y, ∑' x, (μ x : ℝ≥0∞) * K x y = μ y) ∧
    ¬ (∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0) ∧
    ¬ (∀ t : ℝ, 0 ≤ t → ∀ y, ∑' x, (μ x : ℝ≥0∞) * ctmcMinKernel lam K t x y = μ y) := by
  intro K lam μ
  have hlam : ∀ x, 0 < lam x := by intro x; cases x <;> simp [lam]
  have hK : ∀ x, ∑' y, K x y = 1 := by intro x; cases x <;> simp [K, tsum_fintype]
  have hnot : ¬ (∀ y, HasSum (fun x => (μ x : ℝ) * sourceCtmcGenerator lam K x y) 0) := by
    intro h
    have h0 := (h false).tsum_eq
    rw [tsum_fintype] at h0
    simp [μ, sourceCtmcGenerator, K, lam] at h0
    norm_num at h0
  refine ⟨hlam, hK, ?_, hnot, ?_⟩
  · intro y; cases y <;> simp [μ, K, tsum_fintype]
  · rw [@source_ctmc_finite_state_invariant_iff_raw Bool _ ⊤ _ _ lam K hlam hK μ]
    exact hnot

/-! ### Recurrence and transience are inherited from the embedded chain -/

section Recurrence
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction ProSto.Markov

theorem pathVisitCount_eq_top_iff [DecidableEq E] (x : E) (w : ℕ → E) :
    pathVisitCount x w = ⊤ ↔ ∀ N : ℕ, ∃ n, N ≤ n ∧ w n = x := by
  have h : pathVisitCount x w = (({n | w n = x} : Set ℕ).encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {n | w n = x} (fun _ => (1 : ℝ≥0∞))]
    unfold pathVisitCount
    congr 1; funext n
    simp [Set.indicator]
  rw [h, ENat.toENNReal_eq_top, Set.encard_eq_top_iff]
  constructor
  · intro hinf N
    obtain ⟨n, hn, hlt⟩ := hinf.exists_gt N
    exact ⟨n, hlt.le, hn⟩
  · intro hall
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, hn, hx⟩ := hall (N + 1)
    exact ⟨n, hx, by omega⟩

/-- ch-poisson.tex 1956–1958 (pathwise reduction to the embedded chain): almost surely, the
continuous-time chain visits `x` at arbitrarily large times iff the embedded chain `Z` visits
`x` infinitely often. -/
theorem source_ctmc_visits_iff_embedded (C : SourceCtmcOriginalConstruction Ω E) (x : E) :
    ∀ᵐ ω ∂C.chain.measure, (∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧ C.path ω t = x) ↔
      (∀ N : ℕ, ∃ n, N ≤ n ∧ C.chain.trajectory ω n = x) := by
  let _ := C.chain.probability
  filter_upwards [(source_gen_defined_all_times C).2, sourceCtmc_waits_positive_ae C.chain.measure
    (fun k ω => C.chain.trajectory ω k) C.waits C.rate C.rate_pos C.wait_law] with ω hint hpos
  set a : ℕ → ℝ := sourcePoissonArrival
    (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) with ha
  have hsucc : ∀ n, a (n + 1) = a n + sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits n ω := by
    intro n; simp [ha, sourcePoissonArrival, Finset.sum_range_succ]
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => by
    rw [hsucc]; linarith [hpos n]
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have : a 0 = 0 := by simp [ha, sourcePoissonArrival]
    rw [← this]; exact hmono (Nat.zero_le n)
  have hunb : ∀ M : ℝ, ∃ N, M < a N := by
    intro M
    by_contra hcon
    push Not at hcon
    obtain ⟨n, ⟨-, hlt, -⟩, -⟩ := hint ⟨max M 0 + 1, by positivity⟩
    have := hcon (n + 1)
    have hlt' : max M 0 + 1 < a (n + 1) := hlt
    linarith [le_max_left M 0]
  constructor
  · intro hX N
    obtain ⟨t, hNt, hxt⟩ := hX ⟨a N, ha0 N⟩
    obtain ⟨m, ⟨hm1, hm2, hm3⟩, -⟩ := hint t
    refine ⟨m, ?_, hm3 ▸ hxt⟩
    by_contra hlt
    push Not at hlt
    have h1 : a (m + 1) ≤ a N := hmono (by omega)
    have h2 : (a N : ℝ) ≤ t := hNt
    linarith
  · intro hZ T
    obtain ⟨N, hN⟩ := hunb T
    obtain ⟨n, hNn, hx⟩ := hZ N
    refine ⟨⟨a n, ha0 n⟩, ?_, ?_⟩
    · change (T : ℝ) ≤ a n; linarith [hmono hNn]
    · obtain ⟨m, ⟨hm1, hm2, hm3⟩, -⟩ := hint ⟨a n, ha0 n⟩
      have hsm : StrictMono a := strictMono_nat_of_lt_succ fun k => by
        rw [hsucc]; linarith [hpos k]
      have h1 : a m ≤ a n := hm1
      have h2 : a n < a (m + 1) := hm2
      have hmn : m ≤ n := hsm.le_iff_le.mp h1
      have hnm : n < m + 1 := hsm.lt_iff_lt.mp h2
      have : m = n := by omega
      rw [hm3, this, hx]

/-- ch-poisson.tex 1957–1958, «La récurrence/transience des états est héritée de celle de
`P`»: for the actual non-explosive chain started at `x` (`ν = δ_x`),
* `x` is recurrent for the jump kernel `P` (return probability `1`) iff almost surely the
  continuous-time chain is at `x` at arbitrarily large times;
* `x` is transient for `P` (return probability `< 1`) iff almost surely the continuous-time chain
  eventually leaves `x` forever. -/
theorem source_ctmc_recurrence_inherited [DecidableEq E] (C : SourceCtmcOriginalConstruction Ω E)
    (x : E) (hstart : C.chain.initialLaw = fun z => if z = x then 1 else 0) :
    (sourceStateRecurrent C.chain.transition C.chain.transition_row_sum x ↔
      ∀ᵐ ω ∂C.chain.measure, ∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧ C.path ω t = x) ∧
    (sourceStateTransient C.chain.transition C.chain.transition_row_sum x ↔
      ∀ᵐ ω ∂C.chain.measure, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → C.path ω t ≠ x) := by
  let _ := C.chain.probability
  set K := C.chain.transition
  set hK := C.chain.transition_row_sum
  have hS : C.chain.measure (C.chain.trajectory ⁻¹' pathInfiniteVisitsSet x) =
      (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet x) :=
    sourceMarkov_infiniteVisits_probability C.chain K hK x hstart rfl x
  have hmeas : MeasurableSet (C.chain.trajectory ⁻¹' pathInfiniteVisitsSet x) :=
    (pathInfiniteVisitsSet_measurable x).preimage C.chain.measurable_trajectory
  have hvis := source_ctmc_visits_iff_embedded C x
  -- recurrent ⇒ visits forever
  have hrec : sourceStateRecurrent K hK x →
      ∀ᵐ ω ∂C.chain.measure, ∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧ C.path ω t = x := by
    intro hr
    have hcan := sourceStateRecurrent_infiniteVisits_ae K hK x hr
    have h1 : (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet x) = 1 := by
      let _ := (canonicalSourceLawFrom K hK x).probability
      exact (prob_compl_eq_zero_iff (pathInfiniteVisitsSet_measurable x)).mp (ae_iff.mp hcan)
    rw [← hS] at h1
    have hae : ∀ᵐ ω ∂C.chain.measure, C.chain.trajectory ω ∈ pathInfiniteVisitsSet x :=
      ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr h1)
    filter_upwards [hae, hvis] with ω h hv
    exact hv.mpr ((pathVisitCount_eq_top_iff x _).mp h)
  -- transient ⇒ eventually leaves
  have htr : sourceStateTransient K hK x →
      ∀ᵐ ω ∂C.chain.measure, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → C.path ω t ≠ x := by
    intro ht
    have h0 := (canonical_markovGH_source_theorem K hK).2.1 x ht
    rw [← hS] at h0
    have hae : ∀ᵐ ω ∂C.chain.measure, C.chain.trajectory ω ∉ pathInfiniteVisitsSet x :=
      measure_eq_zero_iff_ae_notMem.mp h0
    filter_upwards [hae, hvis] with ω h hv
    have hn : ¬ ∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧ C.path ω t = x := fun hall =>
      h ((pathVisitCount_eq_top_iff x _).mpr (hv.mp hall))
    push Not at hn
    exact hn
  have hexcl : ¬ ((∀ᵐ ω ∂C.chain.measure, ∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧ C.path ω t = x) ∧
      ∀ᵐ ω ∂C.chain.measure, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → C.path ω t ≠ x) := by
    rintro ⟨h1, h2⟩
    have hfalse : ∀ᵐ ω ∂C.chain.measure, False := by
      filter_upwards [h1, h2] with ω a b
      obtain ⟨T, hT⟩ := b
      obtain ⟨t, ht, hx⟩ := a T
      exact hT t ht hx
    have h0 := ae_iff.mp hfalse
    simp only [not_false_eq_true, Set.setOf_true, measure_univ] at h0
    exact one_ne_zero h0
  refine ⟨⟨hrec, fun h => ?_⟩, ⟨htr, fun h => ?_⟩⟩
  · by_contra hr
    exact hexcl ⟨h, htr ((sourceStateTransient_iff_not_recurrent K hK x).mpr hr)⟩
  · rw [sourceStateTransient_iff_not_recurrent]
    intro hr
    exact hexcl ⟨hrec hr, h⟩

end Recurrence

end ProSto.Poisson
