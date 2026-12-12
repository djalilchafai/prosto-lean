import ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLT

/-!
# Partiel 2026–2027, exercise « TLC martingale avec variance limite aléatoire » (part a, 2)

Source: `partiel-prosto-2026-2027.tex`, statement lines 323–346 (questions 5, 6, 7).
Setting and notation: `ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLT`.

* `I_{n,k}^{(K)} = 1_{V ≤ K} 1_{|P_{n,k}(t)| ≥ q(t)/2}` is `indK P ℱ M a V K t n k`.
* `Z_{n,j}^{(K)} = Π_{k=1}^j [1 + I_{n,k}^{(K)} (e^{itΔ_k/a_n}/φ_{n,k}(t) - 1)]` is
  `Zk P ℱ M a V K t n j`. Lean's division (`z / 0 = 0`) defines the fraction everywhere; this
  is harmless and faithful to "la fraction n'étant considérée que sur `{I=1}`": on `{I = 0}`
  the factor is `1` whatever the fraction is, and on `{I = 1}` one has `φ_{n,k}(t) ≠ 0`
  (because `|P_{n,k}(t)| ≥ q(t)/2 > 0`), see `phi_ne_zero_of_indK`.
* `A_n(t) = {|P_{n,n}(t) - q(t)| < q(t)/2}` is `eventA`.
* Bounded `ℱ_0`-measurable random variables `Y` are taken complex-valued (this contains the
  real case); "bornée" is encoded by an a.s. bound `‖Y‖ ≤ c`.
* The admitted inequality of question 2 is not needed as a hypothesis here: it is proved in the
  setting module (`taylorRemainderHyp_one`).
-/

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal Topology NNReal

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Exams.P2627Ex5

open ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `I_{n,k}^{(K)} = 1_{V ≤ K} 1_{|P_{n,k}(t)| ≥ q(t)/2}` (line 324). -/
def indK (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (V : Ω → ℝ)
    (K t : ℝ) (n k : ℕ) : Ω → ℝ := fun ω =>
  if V ω ≤ K ∧ qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖ then 1 else 0

theorem indK_eq_indicator_mul (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (V : Ω → ℝ) (K t : ℝ) (n k : ℕ) (ω : Ω) :
    indK P ℱ M a V K t n k ω = ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℝ)) ω) *
      ({ω | qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖}.indicator (fun _ => (1 : ℝ)) ω) := by
  unfold indK
  by_cases h1 : V ω ≤ K <;> by_cases h2 : qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖ <;>
    simp [Set.indicator, h1, h2]

/-- `Z_{n,j}^{(K)}` (lines 327–330). -/
def Zk (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (V : Ω → ℝ)
    (K t : ℝ) (n j : ℕ) : Ω → ℂ := fun ω =>
  ∏ k ∈ Finset.Icc 1 j,
    (1 + (indK P ℱ M a V K t n k ω : ℂ) * (charIncr M a t n k ω / phi P ℱ M a t n k ω - 1))

/-- `A_n(t) = {|P_{n,n}(t) - q(t)| < q(t)/2}` (line 334). -/
def eventA (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (V : Ω → ℝ)
    (t : ℝ) (n : ℕ) : Set Ω :=
  {ω | ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ < qlim V t ω / 2}

/-! ## Deterministic lemmas on the products -/

section Deterministic

variable (φ e : ℕ → ℂ) (q : ℝ) (c : Prop) [Decidable c]

/-- `P_j = Π_{k=1}^j φ_k`. -/
def dProd (j : ℕ) : ℂ := ∏ k ∈ Finset.Icc 1 j, φ k

/-- `I_k = 1_c 1_{|P_k| ≥ q/2}`. -/
def dInd (k : ℕ) : ℝ := if c ∧ q / 2 ≤ ‖dProd φ k‖ then 1 else 0

/-- `Z_j = Π_{k=1}^j (1 + I_k (e_k/φ_k - 1))`. -/
def dZ (j : ℕ) : ℂ := ∏ k ∈ Finset.Icc 1 j, (1 + (dInd φ q c k : ℂ) * (e k / φ k - 1))

theorem dProd_zero : dProd φ 0 = 1 := by simp [dProd]

theorem dProd_succ (j : ℕ) : dProd φ (j + 1) = dProd φ j * φ (j + 1) := by
  simp only [dProd]; rw [Finset.prod_Icc_succ_top (by omega)]

theorem dZ_zero : dZ φ e q c 0 = 1 := by simp [dZ]

theorem dZ_succ (j : ℕ) : dZ φ e q c (j + 1) =
    dZ φ e q c j * (1 + (dInd φ q c (j + 1) : ℂ) * (e (j + 1) / φ (j + 1) - 1)) := by
  simp only [dZ]; rw [Finset.prod_Icc_succ_top (by omega)]

theorem dInd_eq_zero_or_one (k : ℕ) : dInd φ q c k = 0 ∨ dInd φ q c k = 1 := by
  unfold dInd; split_ifs <;> simp

theorem norm_dProd_antitone (hφ : ∀ k, ‖φ k‖ ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    ‖dProd φ j‖ ≤ ‖dProd φ i‖ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [dProd_succ, norm_mul]
    calc ‖dProd φ j‖ * ‖φ (j + 1)‖ ≤ ‖dProd φ j‖ * 1 :=
          mul_le_mul_of_nonneg_left (hφ _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact ih

theorem dZ_of_not (hc : ¬ c) (j : ℕ) : dZ φ e q c j = 1 := by
  induction j with
  | zero => exact dZ_zero φ e q c
  | succ j ih => rw [dZ_succ, ih]; simp [dInd, hc]

/-- The invariant behind the bound of question 5. -/
theorem dZ_invariant (hq : 0 < q) (he : ∀ k, ‖e k‖ = 1) (hφ : ∀ k, ‖φ k‖ ≤ 1) (j : ℕ) :
    ‖dZ φ e q c j‖ ≤ max 1 (2 / q) ∧
      (j = 0 ∨ dInd φ q c j = 1 → ‖dZ φ e q c j‖ * ‖dProd φ j‖ = 1) := by
  induction j with
  | zero => simp [dZ_zero, dProd_zero]
  | succ j ih =>
    rcases dInd_eq_zero_or_one φ q c (j + 1) with h0 | h1
    · rw [dZ_succ, h0]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one]
      refine ⟨ih.1, fun hh => ?_⟩
      rcases hh with hh | hh
      · omega
      · norm_num [h0] at hh
    · have hI := h1
      unfold dInd at hI
      split_ifs at hI with hcond
      swap; · norm_num at hI
      obtain ⟨hc, hP⟩ := hcond
      have hPj : ‖dProd φ (j + 1)‖ ≤ ‖dProd φ j‖ := norm_dProd_antitone φ hφ (Nat.le_succ j)
      have hprev : j = 0 ∨ dInd φ q c j = 1 := by
        rcases Nat.eq_zero_or_pos j with hj | hj
        · exact Or.inl hj
        · right; unfold dInd; rw [ite_eq_left ⟨hc, hP.trans hPj⟩]
      have hZP := ih.2 hprev
      have hPpos : 0 < ‖dProd φ (j + 1)‖ := lt_of_lt_of_le (by positivity) hP
      have hφne : φ (j + 1) ≠ 0 := by
        intro h0; rw [dProd_succ, h0, mul_zero, norm_zero] at hPpos; exact lt_irrefl _ hPpos
      have hφpos : 0 < ‖φ (j + 1)‖ := norm_pos_iff.mpr hφne
      have hZs : dZ φ e q c (j + 1) = dZ φ e q c j * (e (j + 1) / φ (j + 1)) := by
        rw [dZ_succ, h1]; simp
      have hprod : ‖dZ φ e q c (j + 1)‖ * ‖dProd φ (j + 1)‖ = 1 := by
        rw [hZs, dProd_succ, norm_mul, norm_mul, norm_div, he]
        have : ‖dZ φ e q c j‖ * (1 / ‖φ (j + 1)‖) * (‖dProd φ j‖ * ‖φ (j + 1)‖) =
            ‖dZ φ e q c j‖ * ‖dProd φ j‖ := by field_simp
        rw [this, hZP]
      refine ⟨?_, fun _ => hprod⟩
      have : ‖dZ φ e q c (j + 1)‖ = 1 / ‖dProd φ (j + 1)‖ := by
        rw [eq_div_iff hPpos.ne']; exact hprod
      rw [this]
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_div_iff₀ hPpos hq]
      linarith

/-- On `c ∧ ‖P_n - q‖ < q/2`, all `I_k = 1` (`1 ≤ k ≤ n`) and `Z_n P_n = Π_{k=1}^n e_k`. -/
theorem dZ_mul_dProd (hq : 0 < q) (hφ : ∀ k, ‖φ k‖ ≤ 1) (n : ℕ) (hc : c)
    (hA : ‖dProd φ n - (q : ℂ)‖ < q / 2) :
    (∀ k ∈ Finset.Icc 1 n, dInd φ q c k = 1) ∧
      dZ φ e q c n * dProd φ n = ∏ k ∈ Finset.Icc 1 n, e k := by
  have hPn : q / 2 < ‖dProd φ n‖ := by
    have h1 : ‖(q : ℂ)‖ ≤ ‖dProd φ n - (q : ℂ)‖ + ‖dProd φ n‖ := by
      have := norm_sub_le (dProd φ n) (dProd φ n - (q : ℂ))
      simp only [sub_sub_cancel] at this
      linarith [norm_sub_rev (dProd φ n) ((dProd φ n - (q : ℂ)))]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at h1
    linarith
  have hI : ∀ k ≤ n, 1 ≤ k → dInd φ q c k = 1 := fun k hk _ => by
    unfold dInd
    rw [ite_eq_left ⟨hc, (hPn.le.trans (norm_dProd_antitone φ hφ hk))⟩]
  refine ⟨fun k hk => hI k (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1, ?_⟩
  have key : ∀ j ≤ n, dZ φ e q c j * dProd φ j = ∏ k ∈ Finset.Icc 1 j, e k := by
    intro j hj
    induction j with
    | zero => simp [dZ_zero, dProd_zero]
    | succ j ih =>
      have hPpos : 0 < ‖dProd φ (j + 1)‖ :=
        lt_of_lt_of_le (by linarith) (hPn.le.trans (norm_dProd_antitone φ hφ hj))
      have hφne : φ (j + 1) ≠ 0 := by
        intro h0; rw [dProd_succ, h0, mul_zero, norm_zero] at hPpos; exact lt_irrefl _ hPpos
      rw [dZ_succ, hI (j + 1) hj (by omega), dProd_succ, Finset.prod_Icc_succ_top (by omega),
        ← ih (by omega)]
      simp only [Complex.ofReal_one]
      field_simp
      ring
  exact key n le_rfl

end Deterministic

/-! ## Questions 5–7 -/

section Questions

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

theorem prodPhi_eq_dProd (t : ℝ) (n j : ℕ) (ω : Ω) :
    prodPhi P ℱ M a t n j ω = dProd (fun k => phi P ℱ M a t n k ω) j := rfl

theorem indK_eq_dInd (K t : ℝ) (n k : ℕ) (ω : Ω) :
    indK P ℱ M a V K t n k ω =
      dInd (fun k => phi P ℱ M a t n k ω) (qlim V t ω) (V ω ≤ K) k := rfl

theorem Zk_eq_dZ (K t : ℝ) (n j : ℕ) (ω : Ω) :
    Zk P ℱ M a V K t n j ω = dZ (fun k => phi P ℱ M a t n k ω) (fun k => charIncr M a t n k ω)
      (qlim V t ω) (V ω ≤ K) j := rfl

/-- On `{I_{n,k}^{(K)} = 1}` (`k ≥ 1`), `φ_{n,k}(t) ≠ 0` (so the fraction in `Z` is a genuine
one). -/
theorem phi_ne_zero_of_indK {K t : ℝ} {n k : ℕ} {ω : Ω} (hk : 1 ≤ k)
    (hI : indK P ℱ M a V K t n k ω = 1) : phi P ℱ M a t n k ω ≠ 0 := by
  unfold indK at hI
  split_ifs at hI with hc
  swap; · norm_num at hI
  intro h0
  have hpos : 0 < ‖prodPhi P ℱ M a t n k ω‖ := lt_of_lt_of_le (by
    have := qlim_pos (V := V) t ω; positivity) hc.2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [prodPhi_eq_dProd, dProd_succ, h0, mul_zero, norm_zero] at hpos
  exact lt_irrefl _ hpos

theorem integrable_of_bdd {f : Ω → ℂ} (hf : AEStronglyMeasurable f P) (C : ℝ)
    (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf hb

theorem condExp_mul_left_of_bound {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → ℂ}
    (hf : StronglyMeasurable[m] f) (hg : Integrable g P) (c : ℝ)
    (hfb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ c) :
    P[fun ω => f ω * g ω | m] =ᵐ[P] fun ω => f ω * P[g | m] ω := by
  simpa using condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hm hf hg c
    hfb

theorem measurable_prodPhi_filt (t : ℝ) (n k : ℕ) :
    Measurable[ℱ (k - 1)] (prodPhi P ℱ M a t n k) := by
  unfold prodPhi
  refine Finset.measurable_prod _ fun j hj => ?_
  have hj' : j - 1 ≤ k - 1 := by have := (Finset.mem_Icc.mp hj).2; omega
  exact ((stronglyMeasurable_condExp (m := ℱ (j - 1))).mono (ℱ.mono hj')).measurable

theorem Setting.measurable_V_filt (h : Setting P ℱ M a V) (i : ℕ) : Measurable[ℱ i] V :=
  h.V_measurable.mono (ℱ.mono (Nat.zero_le i)) le_rfl

theorem Setting.measurable_qlim_filt (h : Setting P ℱ M a V) (t : ℝ) (i : ℕ) :
    Measurable[ℱ i] (qlim V t) :=
  Real.measurable_exp.comp ((measurable_const.mul (h.measurable_V_filt i)).neg)

/-- **Question 5, first part** (line 325): `I_{n,k}^{(K)}` is `ℱ_{k-1}`-measurable. -/
theorem q5_indK_measurable (h : Setting P ℱ M a V) (K t : ℝ) (n k : ℕ) :
    Measurable[ℱ (k - 1)] (indK P ℱ M a V K t n k) := by
  have hs : MeasurableSet[ℱ (k - 1)]
      {ω | V ω ≤ K ∧ qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖} :=
    (measurableSet_le (h.measurable_V_filt _) measurable_const).inter
      (measurableSet_le ((h.measurable_qlim_filt t _).div_const 2)
        (measurable_norm.comp (measurable_prodPhi_filt t n k)))
  have e : indK P ℱ M a V K t n k = {ω | V ω ≤ K ∧ qlim V t ω / 2 ≤
      ‖prodPhi P ℱ M a t n k ω‖}.indicator (fun _ => (1 : ℝ)) := by
    funext ω; simp only [indK, Set.indicator, Set.mem_ofPred_eq]
  rw [e]
  exact (measurable_const (a := (1 : ℝ))).indicator hs

theorem q5_indK_stronglyMeasurable (h : Setting P ℱ M a V) (K t : ℝ) (n k : ℕ) :
    StronglyMeasurable[ℱ (k - 1)] (indK P ℱ M a V K t n k) :=
  (q5_indK_measurable h K t n k).stronglyMeasurable

theorem Setting.measurable_charIncr_filt (h : Setting P ℱ M a V) (t : ℝ) (n k : ℕ) :
    Measurable[ℱ k] (charIncr M a t n k) := by
  have h1 : Measurable[ℱ k] (M k) := (h.martingale.1 k).measurable
  have h2 : Measurable[ℱ k] (M (k - 1)) :=
    ((h.martingale.1 (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))).measurable
  have hx : Measurable[ℱ k] (fun ω => t * incr M k ω / a n) :=
    ((h1.sub h2).const_mul t).div_const _
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hx).mul_const I)

theorem measurable_phi_filt (t : ℝ) (n k : ℕ) : Measurable[ℱ (k - 1)] (phi P ℱ M a t n k) :=
  (stronglyMeasurable_condExp (m := ℱ (k - 1))).measurable

theorem Setting.measurable_Zk_filt (h : Setting P ℱ M a V) (K t : ℝ) (n j : ℕ) :
    Measurable[ℱ j] (Zk P ℱ M a V K t n j) := by
  unfold Zk
  refine Finset.measurable_prod _ fun k hk => ?_
  have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
  have hI : Measurable[ℱ j] (indK P ℱ M a V K t n k) :=
    (q5_indK_measurable h K t n k).mono (ℱ.mono (by omega)) le_rfl
  have hE : Measurable[ℱ j] (charIncr M a t n k) :=
    (h.measurable_charIncr_filt t n k).mono (ℱ.mono hkj) le_rfl
  have hφ : Measurable[ℱ j] (phi P ℱ M a t n k) :=
    (measurable_phi_filt t n k).mono (ℱ.mono (by omega)) le_rfl
  exact measurable_const.add ((Complex.measurable_ofReal.comp hI).mul
    ((hE.div hφ).sub measurable_const))

theorem Setting.measurable_Zk (h : Setting P ℱ M a V) (K t : ℝ) (n j : ℕ) :
    Measurable (Zk P ℱ M a V K t n j) :=
  (h.measurable_Zk_filt K t n j).mono (ℱ.le j) le_rfl

theorem two_exp_ge_one (t K : ℝ) (hK : 0 < K) : 1 ≤ 2 * Real.exp (t ^ 2 * K / 2) := by
  have : 1 ≤ Real.exp (t ^ 2 * K / 2) := Real.one_le_exp (by positivity)
  linarith

theorem two_div_qlim_le {t K : ℝ} {ω : Ω} (hV : V ω ≤ K) :
    2 / qlim V t ω ≤ 2 * Real.exp (t ^ 2 * K / 2) := by
  rw [qlim, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  gcongr
  nlinarith [sq_nonneg t]

/-- **Question 5, bound** (line 332): `|Z_{n,j}^{(K)}| ≤ 2 e^{t²K/2}` a.s. (proved for every
`j`, in particular for `0 ≤ j ≤ n`). -/
theorem q5_Z_bound (K : ℝ) (hK : 0 < K) (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j, ‖Zk P ℱ M a V K t n j ω‖ ≤ 2 * Real.exp (t ^ 2 * K / 2) := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k] with ω hφ j
  rw [Zk_eq_dZ]
  by_cases hc : V ω ≤ K
  · refine ((dZ_invariant _ _ _ _ (qlim_pos t ω) (fun k => norm_charIncr t n k ω) hφ j).1).trans
      (max_le (two_exp_ge_one t K hK) (two_div_qlim_le hc))
  · rw [dZ_of_not _ _ _ _ hc, norm_one]; exact two_exp_ge_one t K hK

theorem Zk_zero (K t : ℝ) (n : ℕ) (ω : Ω) : Zk P ℱ M a V K t n 0 ω = 1 := by simp [Zk]

theorem Zk_succ (K t : ℝ) (n j : ℕ) (ω : Ω) : Zk P ℱ M a V K t n (j + 1) ω =
    Zk P ℱ M a V K t n j ω * (1 + (indK P ℱ M a V K t n (j + 1) ω : ℂ) *
      (charIncr M a t n (j + 1) ω / phi P ℱ M a t n (j + 1) ω - 1)) := by
  simp only [Zk]; rw [Finset.prod_Icc_succ_top (by omega)]

/-- **Question 5, martingale property** (lines 326–331): `(Z_{n,j}^{(K)})_j` is a martingale
for `(ℱ_j)` (proved for all `j ∈ ℕ`, hence in particular on `0 ≤ j ≤ n`). -/
theorem q5_Z_martingale (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (n : ℕ) :
    Martingale (fun j => Zk P ℱ M a V K t n j) ℱ P := by
  set B := 2 * Real.exp (t ^ 2 * K / 2)
  have hbound := q5_Z_bound (P := P) (ℱ := ℱ) (M := M) (a := a) (V := V) K hK t n
  have hint : ∀ j, Integrable (Zk P ℱ M a V K t n j) P := fun j =>
    integrable_of_bdd (h.measurable_Zk K t n j).aestronglyMeasurable B
      (by filter_upwards [hbound] with ω hω; exact hω j)
  refine martingale_nat (fun j => (h.measurable_Zk_filt K t n j).stronglyMeasurable) hint
    (fun i => ?_)
  -- the factor `Y = (1 - I) + (I/φ) e`
  set I' : Ω → ℝ := indK P ℱ M a V K t n (i + 1)
  set e : Ω → ℂ := charIncr M a t n (i + 1)
  set φ : Ω → ℂ := phi P ℱ M a t n (i + 1)
  set w : Ω → ℂ := fun ω => (I' ω : ℂ) / φ ω
  have hIm : Measurable[ℱ i] I' := q5_indK_measurable h K t n (i + 1)
  have hφm : Measurable[ℱ i] φ := measurable_phi_filt t n (i + 1)
  have hwm : Measurable[ℱ i] w := (Complex.measurable_ofReal.comp hIm).div hφm
  have hI01 : ∀ ω, I' ω = 0 ∨ I' ω = 1 := fun ω => by
    simp only [I', indK]; split_ifs <;> simp
  have hwb : ∀ᵐ ω ∂P, ‖w ω‖ ≤ B := by
    filter_upwards [norm_prodPhi_le_one_ae (P := P) (ℱ := ℱ) (M := M) (a := a) t n] with ω hP
    rcases hI01 ω with h0 | h1
    · simp only [w, h0, Complex.ofReal_zero, zero_div, norm_zero]
      exact (two_exp_ge_one t K hK).trans' zero_le_one
    · have hI := h1
      simp only [I', indK] at hI
      split_ifs at hI with hc
      swap; · norm_num at hI
      have hPs : ‖prodPhi P ℱ M a t n (i + 1) ω‖ ≤ ‖φ ω‖ := by
        rw [prodPhi_eq_dProd, dProd_succ, norm_mul, ← prodPhi_eq_dProd]
        calc _ ≤ 1 * ‖φ ω‖ := mul_le_mul_of_nonneg_right (hP i) (norm_nonneg _)
          _ = _ := one_mul _
      have hq := qlim_pos (V := V) t ω
      have hφpos : 0 < ‖φ ω‖ := lt_of_lt_of_le (by positivity) (hc.2.trans hPs)
      simp only [w, h1, Complex.ofReal_one, norm_div, norm_one]
      rw [div_le_iff₀ hφpos]
      have h2 := two_div_qlim_le (t := t) hc.1
      rw [div_le_iff₀ hq] at h2
      have h3 : qlim V t ω ≤ 2 * ‖φ ω‖ := by linarith [hc.2, hPs]
      nlinarith [Real.exp_pos (t ^ 2 * K / 2)]
  have heint : Integrable e P := h.integrable_charIncr t n (i + 1)
  have hwe : Integrable (fun ω => w ω * e ω) P :=
    integrable_of_bdd ((hwm.mono (ℱ.le i) le_rfl).mul
      (h.measurable_charIncr t n (i + 1))).aestronglyMeasurable B
      (by filter_upwards [hwb] with ω hω
          rw [norm_mul, norm_charIncr, mul_one]; exact hω)
  have h1I : Integrable (fun ω => (1 : ℂ) - (I' ω : ℂ)) P :=
    integrable_of_bdd (measurable_const.sub (Complex.measurable_ofReal.comp
      (hIm.mono (ℱ.le i) le_rfl))).aestronglyMeasurable 1
      (.of_forall fun ω => by rcases hI01 ω with h | h <;> simp [h])
  set Y : Ω → ℂ := fun ω => ((1 : ℂ) - (I' ω : ℂ)) + w ω * e ω
  have hY : Integrable Y P := h1I.add hwe
  have hfac : ∀ ω, Zk P ℱ M a V K t n (i + 1) ω = Zk P ℱ M a V K t n i ω * Y ω := fun ω => by
    rw [Zk_succ]
    change Zk P ℱ M a V K t n i ω * (1 + (I' ω : ℂ) * (e ω / φ ω - 1)) =
      Zk P ℱ M a V K t n i ω * (((1 : ℂ) - (I' ω : ℂ)) + (I' ω : ℂ) / φ ω * e ω)
    rcases hI01 ω with h | h <;> rw [h] <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
      <;> ring
  -- conditional expectation of `Y`
  have hY1 : P[Y | ℱ i] =ᵐ[P] fun _ => (1 : ℂ) := by
    have hadd := condExp_add h1I hwe (ℱ i)
    have h1 : P[fun ω => (1 : ℂ) - (I' ω : ℂ) | ℱ i] = fun ω => (1 : ℂ) - (I' ω : ℂ) :=
      condExp_of_stronglyMeasurable (ℱ.le i)
        ((measurable_const.sub (Complex.measurable_ofReal.comp hIm)).stronglyMeasurable) h1I
    have h2 := condExp_mul_left_of_bound (P := P) (ℱ.le i) hwm.stronglyMeasurable heint B hwb
    filter_upwards [hadd, h2] with ω haω h2ω
    change P[(fun ω => (1 : ℂ) - (I' ω : ℂ)) + (fun ω => w ω * e ω) | ℱ i] ω = 1
    rw [haω, Pi.add_apply, h1, h2ω]
    change (1 : ℂ) - (I' ω : ℂ) + w ω * φ ω = 1
    rcases hI01 ω with h0 | h1'
    · simp [w, h0]
    · have hne : φ ω ≠ 0 := phi_ne_zero_of_indK (by omega) h1'
      simp only [w, h1', Complex.ofReal_one]
      field_simp
      ring
  have hZY : P[fun ω => Zk P ℱ M a V K t n i ω * Y ω | ℱ i] =ᵐ[P]
      fun ω => Zk P ℱ M a V K t n i ω * P[Y | ℱ i] ω :=
    condExp_mul_left_of_bound (P := P) (ℱ.le i) (h.measurable_Zk_filt K t n i).stronglyMeasurable
      hY B (by filter_upwards [hbound] with ω hω; exact hω i)
  have hfun : (fun ω => Zk P ℱ M a V K t n (i + 1) ω) =
      fun ω => Zk P ℱ M a V K t n i ω * Y ω := funext hfac
  change Zk P ℱ M a V K t n i =ᵐ[P] P[fun ω => Zk P ℱ M a V K t n (i + 1) ω | ℱ i]
  rw [hfun]
  filter_upwards [hZY, hY1] with ω h1 h2
  rw [h1, h2, mul_one]

/-- `Σ_{k=1}^n (f_k - f_{k-1}) = f_n - f_0`. -/
theorem sum_Icc_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp

/-- **Question 6, first part** (lines 335–337): a.s., on `{V ≤ K} ∩ A_n(t)`, `I_{n,k}^{(K)} = 1`
for every `1 ≤ k ≤ n` and `e^{itM_n/a_n} = Z_{n,n}^{(K)} P_{n,n}(t)`. -/
theorem q6_identity (h : Setting P ℱ M a V) (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ω ∈ eventA P ℱ M a V t n →
      (∀ k ∈ Finset.Icc 1 n, indK P ℱ M a V K t n k ω = 1) ∧
      cexp ((t * M n ω / a n : ℝ) * I) =
        Zk P ℱ M a V K t n n ω * prodPhi P ℱ M a t n n ω := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k, h.start] with ω hφ h0 hV hA
  have key := dZ_mul_dProd (fun k => phi P ℱ M a t n k ω) (fun k => charIncr M a t n k ω)
    (qlim V t ω) (V ω ≤ K) (qlim_pos t ω) hφ n hV hA
  refine ⟨fun k hk => key.1 k hk, ?_⟩
  rw [Zk_eq_dZ, prodPhi_eq_dProd, key.2]
  simp only [charIncr]
  rw [← Complex.exp_sum, ← Finset.sum_mul]
  congr 1
  push_cast
  have htel := sum_Icc_telescope (fun k => M k ω) n
  have h0' : M 0 ω = 0 := h0
  rw [h0', sub_zero] at htel
  have : ∑ k ∈ Finset.Icc 1 n, ((t : ℂ) * (incr M k ω : ℂ) / (a n : ℂ)) =
      (t : ℂ) * ((∑ k ∈ Finset.Icc 1 n, incr M k ω : ℝ) : ℂ) / (a n : ℂ) := by
    push_cast; rw [Finset.mul_sum, Finset.sum_div]
  rw [this]
  simp only [incr] at *
  rw [htel]

/-- Martingale identity used in question 6: `E(G Z_{n,n}) = E(G Z_{n,0}) = E(G)` for `G`
bounded `ℱ_0`-measurable. -/
theorem integral_mul_Zk (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (n : ℕ)
    (G : Ω → ℂ) (hG : StronglyMeasurable[ℱ 0] G) (C : ℝ) (hGb : ∀ᵐ ω ∂P, ‖G ω‖ ≤ C) :
    ∫ ω, G ω * Zk P ℱ M a V K t n n ω ∂P = ∫ ω, G ω ∂P := by
  have hmart := q5_Z_martingale h hK t n
  have h1 := hmart.condExp_ae_eq (Nat.zero_le n)
  have h2 := condExp_mul_left_of_bound (P := P) (ℱ.le 0) hG (hmart.integrable n) C hGb
  rw [← integral_condExp (ℱ.le 0) (f := fun ω => G ω * Zk P ℱ M a V K t n n ω)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [h2ω, h1ω, Zk_zero, mul_one]

theorem Setting.measurable_V (h : Setting P ℱ M a V) : Measurable V :=
  h.V_measurable.mono (ℱ.le 0) le_rfl

theorem Setting.measurable_cexpM (h : Setting P ℱ M a V) (t : ℝ) (n : ℕ) :
    Measurable (fun ω => cexp ((t * M n ω / a n : ℝ) * I)) := by
  have : Measurable (M n) := ((h.martingale.1 n).mono (ℱ.le n)).measurable
  fun_prop

theorem norm_cexpM (t : ℝ) (n : ℕ) (ω : Ω) : ‖cexp ((t * M n ω / a n : ℝ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- **Question 6, second part** (lines 338–342): for every bounded `ℱ_0`-measurable `Y`,
`E(Y 1_{V≤K} e^{itM_n/a_n}) → E(Y 1_{V≤K} e^{-t²V/2})`. -/
theorem q6_limit (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (Y : Ω → ℂ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    Tendsto (fun n => ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        cexp ((t * M n ω / a n : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P)) := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  set B := 2 * Real.exp (t ^ 2 * K / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set qK := Real.exp (-(t ^ 2 / 2 * K)) with hqKdef
  have hqK : 0 < qK := Real.exp_pos _
  set ind : Ω → ℂ := {ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) with hinddef
  set W : Ω → ℂ := fun ω => Y ω * ind ω with hWdef
  have hVs : MeasurableSet[ℱ 0] {ω | V ω ≤ K} := measurableSet_le h.V_measurable measurable_const
  have hindm : StronglyMeasurable[ℱ 0] ind := stronglyMeasurable_const.indicator hVs
  have hWm : StronglyMeasurable[ℱ 0] W := hYm.mul hindm
  have hWm' : Measurable W := (hWm.mono (ℱ.le 0)).measurable
  have hind1 : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω => by
    simp only [ind, Set.indicator]; split_ifs <;> simp
  have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ c := by
    filter_upwards [hYb] with ω hω
    simp only [W, norm_mul]
    calc ‖Y ω‖ * ‖ind ω‖ ≤ c * 1 := mul_le_mul hω (hind1 ω) (norm_nonneg _) hc
      _ = c := mul_one c
  set qC : Ω → ℂ := fun ω => (qlim V t ω : ℂ) with hqCdef
  have hqCm : Measurable qC := Complex.measurable_ofReal.comp (measurable_qlim h t)
  have hqC1 : ∀ᵐ ω ∂P, ‖qC ω‖ ≤ 1 := by
    filter_upwards [qlim_le_one h t] with ω hω
    simp only [qC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qlim_pos t ω)]; exact hω
  have hlim : (fun ω => Y ω * ind ω * (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ)) =
      fun ω => W ω * qC ω := by
    funext ω; simp only [W, qC, qlim]; ring_nf
  rw [hlim]
  have hZb := q5_Z_bound (P := P) (ℱ := ℱ) (M := M) (a := a) (V := V) K hK t
  set S : ℕ → Set Ω := fun n => {ω | qK / 2 ≤ ‖prodPhi P ℱ M a t n n ω - qC ω‖}
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le measurable_const ((measurable_prodPhi t n n).sub hqCm).norm
  -- the bound
  have hbound : ∀ n, ‖∫ ω, Y ω * ind ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P -
      ∫ ω, W ω * qC ω ∂P‖ ≤ c * B * ∫ ω, ‖prodPhi P ℱ M a t n n ω - qC ω‖ ∂P +
        c * (1 + B) * P.real (S n) := by
    intro n
    set X : Ω → ℂ := fun ω => cexp ((t * M n ω / a n : ℝ) * I)
    have hXm : Measurable X := h.measurable_cexpM t n
    set Zn := Zk P ℱ M a V K t n n
    have hZm : Measurable Zn := h.measurable_Zk K t n n
    set Pn := prodPhi P ℱ M a t n n
    have hPm : Measurable Pn := measurable_prodPhi t n n
    have hP1 := norm_prodPhi_le_one_ae (P := P) (ℱ := ℱ) (M := M) (a := a) t n
    have i1 : Integrable (fun ω => W ω * Zn ω * (Pn ω - qC ω)) P :=
      integrable_of_bdd ((hWm'.mul hZm).mul (hPm.sub hqCm)).aestronglyMeasurable (c * B * 2)
        (by filter_upwards [hWb, hZb n, hP1, hqC1] with ω h1 h2 h3 h4
            rw [norm_mul, norm_mul]
            have : ‖Pn ω - qC ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h3 n])
            have := h2 n
            gcongr)
    have i2 : Integrable (fun ω => W ω * Zn ω * qC ω) P :=
      integrable_of_bdd ((hWm'.mul hZm).mul hqCm).aestronglyMeasurable (c * B * 1)
        (by filter_upwards [hWb, hZb n, hqC1] with ω h1 h2 h4
            rw [norm_mul, norm_mul]
            have := h2 n
            gcongr)
    have i3 : Integrable (fun ω => W ω * (X ω - Zn ω * Pn ω)) P :=
      integrable_of_bdd (hWm'.mul (hXm.sub (hZm.mul hPm))).aestronglyMeasurable (c * (1 + B))
        (by filter_upwards [hWb, hZb n, hP1] with ω h1 h2 h3
            rw [norm_mul]
            have : ‖X ω - Zn ω * Pn ω‖ ≤ 1 + B := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, norm_cexpM]
              have := h2 n; have := h3 n
              nlinarith [norm_nonneg (Zn ω), norm_nonneg (Pn ω)]
            gcongr)
    have hsplit : (fun ω => Y ω * ind ω * X ω) = fun ω =>
        (W ω * Zn ω * (Pn ω - qC ω) + W ω * Zn ω * qC ω) + W ω * (X ω - Zn ω * Pn ω) := by
      funext ω; simp only [W]; ring
    have hmid : ∫ ω, W ω * Zn ω * qC ω ∂P = ∫ ω, W ω * qC ω ∂P := by
      have := integral_mul_Zk h hK t n (fun ω => W ω * qC ω)
        (hWm.mul (Complex.measurable_ofReal.comp (h.measurable_qlim_filt t 0)).stronglyMeasurable) c
        (by filter_upwards [hWb, hqC1] with ω h1 h2
            rw [norm_mul]; calc ‖W ω‖ * ‖qC ω‖ ≤ c * 1 := mul_le_mul h1 h2 (norm_nonneg _) hc
              _ = c := mul_one c)
      rw [← this]
      congr 1; funext ω; ring
    have hI : ∫ ω, Y ω * ind ω * X ω ∂P - ∫ ω, W ω * qC ω ∂P =
        ∫ ω, W ω * Zn ω * (Pn ω - qC ω) ∂P + ∫ ω, W ω * (X ω - Zn ω * Pn ω) ∂P := by
      have i12 : Integrable (fun ω => W ω * Zn ω * (Pn ω - qC ω) + W ω * Zn ω * qC ω) P :=
        i1.add i2
      rw [hsplit, integral_add i12 i3, integral_add i1 i2, hmid]
      ring
    change ‖∫ ω, Y ω * ind ω * X ω ∂P - ∫ ω, W ω * qC ω ∂P‖ ≤ _
    rw [hI]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae i1.norm ((integrable_const (c * B * 2)).mono'
          ((hPm.sub hqCm).norm.const_mul _).aestronglyMeasurable ?_) ?_
      · filter_upwards [hP1, hqC1] with ω h3 h4
        have : ‖Pn ω - qC ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h3 n])
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
      · filter_upwards [hWb, hZb n] with ω h1 h2
        rw [norm_mul, norm_mul]
        have := h2 n
        gcongr
    · refine (norm_integral_le_integral_norm _).trans ?_
      have hT : Integrable ((S n).indicator (fun _ => c * (1 + B))) P :=
        (integrable_const _).indicator (hSm n)
      refine (integral_mono_ae i3.norm hT ?_).trans (le_of_eq ?_)
      · filter_upwards [hWb, hZb n, hP1, q6_identity h K t n] with ω h1 h2 h3 h6
        by_cases hS : ω ∈ S n
        · rw [Set.indicator_of_mem hS, norm_mul]
          have : ‖X ω - Zn ω * Pn ω‖ ≤ 1 + B := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_cexpM]
            have := h2 n; have := h3 n
            nlinarith [norm_nonneg (Zn ω), norm_nonneg (Pn ω)]
          gcongr
        · rw [Set.indicator_of_notMem hS]
          simp only [S, Set.mem_ofPred_eq, not_le] at hS
          by_cases hv : V ω ≤ K
          · have hqq : qK ≤ qlim V t ω := by
              simp only [qK, qlim]
              exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
            have hA : ω ∈ eventA P ℱ M a V t n := by
              simp only [eventA, Set.mem_ofPred_eq]; linarith
            rw [← (h6 hv hA).2, sub_self, mul_zero, norm_zero]
          · have : ind ω = 0 := by simp [ind, hv]
            simp [W, this]
      · rw [integral_indicator_const _ (hSm n), smul_eq_mul, mul_comm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have hL1 := (sol_q4_L1 h t).2
  have hS0 : Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
    have := (tendstoInMeasure_iff_measureReal_norm.mp (q4_prod_tendsto h taylorRemainderHyp_one t))
      (qK / 2) (by positivity)
    exact this
  have := (hL1.const_mul (c * B)).add (hS0.const_mul (c * (1 + B)))
  simpa using this

/-- Truncation error: `|E(Y F) - E(Y 1_{V≤K} F)| ≤ c P(V > K)` when `|F| ≤ 1`. -/
theorem norm_integral_sub_trunc_le (h : Setting P ℱ M a V) (F Y : Ω → ℂ) (hFm : Measurable F)
    (hF : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 1) (hYm : Measurable Y) {c : ℝ} (hc : 0 ≤ c)
    (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) (K : ℝ) :
    ‖∫ ω, Y ω * F ω ∂P - ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * F ω ∂P‖
      ≤ c * P.real {ω | K < V ω} := by
  have hVm := h.measurable_V
  have hs : MeasurableSet {ω | V ω ≤ K} := measurableSet_le hVm measurable_const
  have hT : MeasurableSet {ω | K < V ω} := measurableSet_lt measurable_const hVm
  have hindm : Measurable ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ))) :=
    measurable_const.indicator hs
  have i1 : Integrable (fun ω => Y ω * F ω) P :=
    integrable_of_bdd (hYm.mul hFm).aestronglyMeasurable (c * 1)
      (by filter_upwards [hYb, hF] with ω h1 h2; rw [norm_mul]; gcongr)
  have i2 : Integrable (fun ω => Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * F ω) P :=
    integrable_of_bdd ((hYm.mul hindm).mul hFm).aestronglyMeasurable (c * 1 * 1)
      (by filter_upwards [hYb, hF] with ω h1 h2
          rw [norm_mul, norm_mul]
          have : ‖({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω)‖ ≤ 1 := by
            simp only [Set.indicator]; split_ifs <;> simp
          gcongr)
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (i1.sub i2).norm ((integrable_const c).indicator hT) ?_).trans
    (le_of_eq ?_)
  · filter_upwards [hYb, hF] with ω h1 h2
    by_cases hv : V ω ≤ K
    · have hnT : ω ∉ {ω | K < V ω} := by simp only [Set.mem_ofPred_eq, not_lt]; exact hv
      rw [Set.indicator_of_notMem hnT]
      simp [Set.indicator, hv]
    · have hTm : ω ∈ {ω | K < V ω} := by simp only [Set.mem_ofPred_eq]; exact lt_of_not_ge hv
      rw [Set.indicator_of_mem hTm]
      have h0 : ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) = 0 := by simp [hv]
      simp only [Pi.sub_apply, h0, mul_zero, zero_mul, sub_zero, norm_mul]
      calc ‖Y ω‖ * ‖F ω‖ ≤ c * 1 := mul_le_mul h1 h2 (norm_nonneg _) hc
        _ = c := mul_one c
  · rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]

/-- **Question 7** (lines 343–346): for every bounded `ℱ_0`-measurable `Y`,
`E(Y e^{itM_n/a_n}) → E(Y e^{-t²V/2})` (stable convergence), letting `K → ∞` in question 6. -/
theorem q7_limit (h : Setting P ℱ M a V) (t : ℝ) (Y : Ω → ℂ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    Tendsto (fun n => ∫ ω, Y ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, Y ω * (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P)) := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  have hYm' : Measurable Y := (hYm.mono (ℱ.le 0)).measurable
  have hVm := h.measurable_V
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η := δ / (4 * (c + 1))
  have hη : 0 < η := by positivity
  obtain ⟨A, hA⟩ := exists_measureReal_abs_gt_le (P := P) V hVm hη
  set K := |A| + 1
  have hK : 0 < K := by positivity
  have hT : P.real {ω | K < V ω} ≤ η := by
    refine (measureReal_mono fun ω hω => ?_).trans hA
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := le_abs_self (V ω); have := le_abs_self A
    simp only [K] at hω; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (q6_limit h hK t Y hYm hYb) (δ / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hq1 : ∀ᵐ ω ∂P, ‖((Real.exp (-(t ^ 2 * V ω / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    filter_upwards [h.V_nonneg] with ω hω
    have : 0 ≤ V ω := hω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have e1 := norm_integral_sub_trunc_le h _ Y (h.measurable_cexpM t n)
    (.of_forall fun ω => le_of_eq (norm_cexpM t n ω)) hYm' hc hYb K
  have e2 := norm_integral_sub_trunc_le h (fun ω => ((Real.exp (-(t ^ 2 * V ω / 2)) : ℝ) : ℂ)) Y
    (by fun_prop) hq1 hYm' hc hYb K
  have e3 := hN n hn
  rw [dist_eq_norm] at e3 ⊢
  set a1 := ∫ ω, Y ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P
  set a2 := ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
    cexp ((t * M n ω / a n : ℝ) * I) ∂P
  set a3 := ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
    (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P
  set a4 := ∫ ω, Y ω * (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P
  have key : ‖a1 - a4‖ ≤ c * P.real {ω | K < V ω} + δ / 2 + c * P.real {ω | K < V ω} := by
    have h12 := norm_sub_le_norm_sub_add_norm_sub a1 a2 a4
    have h24 := norm_sub_le_norm_sub_add_norm_sub a2 a3 a4
    have e2' : ‖a3 - a4‖ ≤ c * P.real {ω | K < V ω} := by rw [norm_sub_rev]; exact e2
    linarith
  have hcη : c * P.real {ω | K < V ω} ≤ c * η := mul_le_mul_of_nonneg_left hT hc
  have : c * η < δ / 4 := by
    simp only [η]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Question 6, second part, for a real bounded `ℱ_0`-measurable `Y` (special case). -/
theorem q6_limit_real (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (Y : Ω → ℝ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ c) :
    Tendsto (fun n => ∫ ω, (Y ω : ℂ) * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        cexp ((t * M n ω / a n : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, (Y ω : ℂ) * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P)) :=
  q6_limit h hK t (fun ω => (Y ω : ℂ))
    (Complex.measurable_ofReal.comp hYm.measurable).stronglyMeasurable
    (by filter_upwards [hYb] with ω hω; rwa [Complex.norm_real, Real.norm_eq_abs])

/-- Question 7 for a real bounded `ℱ_0`-measurable `Y` (special case). -/
theorem q7_limit_real (h : Setting P ℱ M a V) (t : ℝ) (Y : Ω → ℝ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ c) :
    Tendsto (fun n => ∫ ω, (Y ω : ℂ) * cexp ((t * M n ω / a n : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, (Y ω : ℂ) * (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P)) :=
  q7_limit h t (fun ω => (Y ω : ℂ))
    (Complex.measurable_ofReal.comp hYm.measurable).stronglyMeasurable
    (by filter_upwards [hYb] with ω hω; rwa [Complex.norm_real, Real.norm_eq_abs])

end Questions

end ProSto.Exams.P2627Ex5
