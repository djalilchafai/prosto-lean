import ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLTLaw

/-!
# Partiel 2026–2027, exercise « TLC martingale avec variance limite aléatoire » (part b, 1)

Source: `partiel-prosto-2026-2027.tex`, "Éléments de solution", lines 825–951 (solutions of
questions 5–9); statement lines 282–356.

This module formalizes the intermediate steps of the solution of questions 5–9. It reuses the
objects and endpoints of part a (`ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLT`,
`...Stable`, `...Law`, namespace `ProSto.Exams.P2627Ex5`):
`Setting`, `incr`, `condVar`, `bracket`, `normBracket`, `charIncr`, `phi`, `prodPhi`, `qlim`,
`indK`, `Zk`, `eventA`, and the theorems `q5_indK_measurable`, `q5_Z_martingale`,
`q5_Z_bound`, `q6_identity`, `integral_mul_Zk`, `q6_limit`, `q7_limit`, `limit_integral`,
`q8_joint_law`, `q9_self_normalized`, ….

Conventions (as in part a): bounded `ℱ_0`-measurable variables `Y` are complex-valued (this
contains the real case) with an a.s. bound `‖Y‖ ≤ c`; a statement proved for every such `c`
holds in particular for `c = ‖Y‖_∞`. Statements involving conditional expectations hold a.s.
-/

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal Topology NNReal

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Exams.P2627Ex5

open ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ## Deterministic lemmas: the initial segment `{1, …, r}` -/

section Deterministic5b

variable (φ e : ℕ → ℂ) (q : ℝ) (c : Prop) [Decidable c]

/-- `r` = the largest `k ≤ n` with `|P_k| ≥ q/2` (or `0`). -/
def dR (n : ℕ) : ℕ := Nat.findGreatest (fun k => q / 2 ≤ ‖dProd φ k‖) n

theorem dR_le (n : ℕ) : dR φ q n ≤ n := Nat.findGreatest_le n

theorem le_norm_dProd_iff (hφ : ∀ k, ‖φ k‖ ≤ 1) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    q / 2 ≤ ‖dProd φ k‖ ↔ k ≤ dR φ q n := by
  constructor
  · intro hP; exact Nat.le_findGreatest hkn hP
  · intro hkr
    have hr0 : dR φ q n ≠ 0 := by omega
    have hP : q / 2 ≤ ‖dProd φ (dR φ q n)‖ := Nat.findGreatest_of_ne_zero rfl hr0
    exact hP.trans (norm_dProd_antitone φ hφ hkr)

theorem dInd_eq_one_iff (hφ : ∀ k, ‖φ k‖ ≤ 1) (hc : c) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    dInd φ q c k = 1 ↔ k ≤ dR φ q n := by
  rw [← le_norm_dProd_iff φ q hφ hk1 hkn]
  by_cases hP : q / 2 ≤ ‖dProd φ k‖ <;> simp [dInd, hc, hP]

theorem dZ_eq_prod (hφ : ∀ k, ‖φ k‖ ≤ 1) (hc : c) {n : ℕ} :
    ∀ j ≤ n, dZ φ e q c j = ∏ k ∈ Finset.Icc 1 (min (dR φ q n) j), e k / φ k := by
  intro j hj
  induction j with
  | zero => simp [dZ_zero]
  | succ j ih =>
    rw [dZ_succ, ih (by omega)]
    by_cases hr : j + 1 ≤ dR φ q n
    · rw [(dInd_eq_one_iff φ q c hφ hc (by omega) hj).mpr hr, min_eq_right hr,
        min_eq_right (by omega : j ≤ dR φ q n), Finset.prod_Icc_succ_top (by omega)]
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel]
    · have h0 : dInd φ q c (j + 1) = 0 := by
        rcases dInd_eq_zero_or_one φ q c (j + 1) with h | h
        · exact h
        · exact absurd ((dInd_eq_one_iff φ q c hφ hc (by omega) hj).mp h) hr
      rw [h0, min_eq_left (by omega : dR φ q n ≤ j + 1), min_eq_left (by omega : dR φ q n ≤ j)]
      simp

theorem norm_prod_div_eq (he : ∀ k, ‖e k‖ = 1) (m : ℕ) :
    ‖∏ k ∈ Finset.Icc 1 m, e k / φ k‖ = 1 / ‖dProd φ m‖ := by
  rw [norm_prod, dProd, norm_prod]
  simp_rw [norm_div, he]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

theorem one_div_norm_dProd_le (hφ : ∀ k, ‖φ k‖ ≤ 1) (hq : 0 < q) (hq2 : q ≤ 2) (n j : ℕ) :
    1 / ‖dProd φ (min (dR φ q n) j)‖ ≤ 2 / q := by
  set m := min (dR φ q n) j with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, dProd_zero, norm_one, le_div_iff₀ hq]; linarith
  · have hP : q / 2 ≤ ‖dProd φ m‖ :=
      (le_norm_dProd_iff φ q hφ hpos (le_trans (min_le_left _ _) (dR_le φ q n))).mpr
        (min_le_left _ _)
    have hpos' : 0 < ‖dProd φ m‖ := lt_of_lt_of_le (by positivity) hP
    rw [div_le_div_iff₀ hpos' hq]; linarith

end Deterministic5b

section Steps

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

/-! ## Solution of question 5 (lines 825–853) -/

/-- Solution lines 825–826: `q(t)` is `ℱ_0`-measurable and `P_{n,k}(t)` is
`ℱ_{k-1}`-measurable. -/
theorem sol_q5_measurability (h : Setting P ℱ M a V) (t : ℝ) (n k : ℕ) :
    Measurable[ℱ 0] (qlim V t) ∧ Measurable[ℱ (k - 1)] (prodPhi P ℱ M a t n k) :=
  ⟨h.measurable_qlim_filt t 0, measurable_prodPhi_filt t n k⟩

/-- Solution lines 828–829: on `{I_{n,k}^{(K)} = 1}`, `P_{n,k}(t) ≠ 0` (because `q(t) > 0`),
hence `φ_{n,k}(t) ≠ 0` (for `k ≥ 1`, the range of the source). Pointwise, no hypothesis. -/
theorem sol_q5_ne_zero_of_indK {K t : ℝ} {n k : ℕ} {ω : Ω}
    (hI : indK P ℱ M a V K t n k ω = 1) :
    prodPhi P ℱ M a t n k ω ≠ 0 ∧ (1 ≤ k → phi P ℱ M a t n k ω ≠ 0) := by
  refine ⟨?_, fun hk => phi_ne_zero_of_indK hk hI⟩
  unfold indK at hI
  split_ifs at hI with hc
  swap; · norm_num at hI
  intro h0
  rw [h0, norm_zero] at hc
  have := qlim_pos (V := V) t ω
  linarith [hc.2]

/-- Solution lines 831–836: `E[1 + I_{n,k}^{(K)} (e^{itΔ_k/a_n}/φ_{n,k}(t) - 1) | ℱ_{k-1}] = 1`
a.s., for `k ≥ 1`. -/
theorem sol_q5_condExp_factor (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω => 1 + (indK P ℱ M a V K t n k ω : ℂ) *
        (charIncr M a t n k ω / phi P ℱ M a t n k ω - 1) | ℱ (k - 1)] =ᵐ[P]
      fun _ => (1 : ℂ) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set B := 2 * Real.exp (t ^ 2 * K / 2)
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
  have hfac : (fun ω => 1 + (I' ω : ℂ) * (e ω / φ ω - 1)) =
      fun ω => ((1 : ℂ) - (I' ω : ℂ)) + w ω * e ω := by
    funext ω
    rcases hI01 ω with h | h <;> simp only [w, h, Complex.ofReal_one, Complex.ofReal_zero] <;>
      ring
  rw [hfac]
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

/-- Solution lines 838–840: the product `Z_{n,j}^{(K)}` is integrable (deterministic bound),
and it is a martingale issued from `1`: `Z_{n,0}^{(K)} = 1`, hence `E Z_{n,j}^{(K)} = 1`. -/
theorem sol_q5_Z_martingale_from_one (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ)
    (n : ℕ) :
    (∀ j, Integrable (Zk P ℱ M a V K t n j) P) ∧
      Martingale (fun j => Zk P ℱ M a V K t n j) ℱ P ∧
      (∀ ω, Zk P ℱ M a V K t n 0 ω = 1) ∧
      (∀ j, ∫ ω, Zk P ℱ M a V K t n j ω ∂P = 1) := by
  have hmart := q5_Z_martingale h hK t n
  refine ⟨hmart.integrable, hmart, Zk_zero K t n, fun j => ?_⟩
  have h1 := hmart.condExp_ae_eq (Nat.zero_le j)
  rw [← integral_condExp (ℱ.le 0) (f := Zk P ℱ M a V K t n j)]
  rw [integral_congr_ae h1]
  simp [Zk_zero]

/-- Solution lines 842–843: `j ↦ |P_{n,j}(t)|` is nonincreasing (a.s., since `|φ_{n,k}| ≤ 1`
a.s.). -/
theorem sol_q5_prodPhi_antitone (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, Antitone (fun j => ‖prodPhi P ℱ M a t n j ω‖) := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k] with ω hφ i j hij
  exact norm_dProd_antitone (fun k => phi P ℱ M a t n k ω) hφ hij

/-- Solution lines 843–845: on `{V ≤ K}`, the indices `1 ≤ k ≤ n` with `I_{n,k}^{(K)} = 1`
form an initial segment `{1, …, r}` (a.s.). -/
theorem sol_q5_initial_segment (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ∃ r ≤ n, ∀ k ∈ Finset.Icc 1 n,
      (indK P ℱ M a V K t n k ω = 1 ↔ k ≤ r) := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k] with ω hφ hV
  refine ⟨dR (fun k => phi P ℱ M a t n k ω) (qlim V t ω) n, dR_le _ _ n, fun k hk => ?_⟩
  rw [indK_eq_dInd]
  exact dInd_eq_one_iff _ _ _ hφ hV (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Solution lines 845–850: a.s. on `{V ≤ K}`, with the initial segment `{1, …, r}`, for every
`0 ≤ j ≤ n`, `|Z_{n,j}^{(K)}| = 1/|P_{n,r∧j}(t)| ≤ 2/q(t) ≤ 2 e^{t²K/2}`. -/
theorem sol_q5_Z_norm_eq (h : Setting P ℱ M a V) (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ∃ r ≤ n,
      (∀ k ∈ Finset.Icc 1 n, (indK P ℱ M a V K t n k ω = 1 ↔ k ≤ r)) ∧
      ∀ j ≤ n, ‖Zk P ℱ M a V K t n j ω‖ = 1 / ‖prodPhi P ℱ M a t n (min r j) ω‖ ∧
        1 / ‖prodPhi P ℱ M a t n (min r j) ω‖ ≤ 2 / qlim V t ω ∧
        2 / qlim V t ω ≤ 2 * Real.exp (t ^ 2 * K / 2) := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k, qlim_le_one h t] with ω hφ hq1 hV
  set φ := fun k => phi P ℱ M a t n k ω
  set e := fun k => charIncr M a t n k ω
  refine ⟨dR φ (qlim V t ω) n, dR_le _ _ n, fun k hk => ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [indK_eq_dInd]
    exact dInd_eq_one_iff _ _ _ hφ hV (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  · rw [Zk_eq_dZ, dZ_eq_prod φ e _ _ hφ hV j hj, norm_prod_div_eq φ e
      (fun k => norm_charIncr t n k ω)]
    rfl
  · exact one_div_norm_dProd_le φ _ hφ (qlim_pos t ω) (by linarith) n j
  · exact two_div_qlim_le hV

/-- Solution lines 852–853: on `{V > K}`, all the indicators vanish and `Z_{n,j}^{(K)} = 1`
(pointwise); the bound `|Z_{n,j}^{(K)}| ≤ 2e^{t²K/2}` therefore holds everywhere (a.s.). -/
theorem sol_q5_outside (K t : ℝ) (hK : 0 < K) (n : ℕ) :
    (∀ ω, K < V ω → (∀ k, indK P ℱ M a V K t n k ω = 0) ∧
        ∀ j, Zk P ℱ M a V K t n j ω = 1) ∧
      ∀ᵐ ω ∂P, ∀ j, ‖Zk P ℱ M a V K t n j ω‖ ≤ 2 * Real.exp (t ^ 2 * K / 2) := by
  refine ⟨fun ω hV => ⟨fun k => ?_, fun j => ?_⟩, q5_Z_bound K hK t n⟩
  · have : ¬ V ω ≤ K := not_le.mpr hV
    simp [indK, this]
  · rw [Zk_eq_dZ]; exact dZ_of_not _ _ _ _ (not_le.mpr hV) j

/-! ## Solution of question 6 (lines 855–893) -/

/-- Solution lines 855–857: on `A_n(t)` (a fortiori on `{V ≤ K} ∩ A_n(t)`),
`|P_{n,n}(t)| > q(t)/2`. Pointwise. -/
theorem sol_q6_prodPhi_gt (t : ℝ) (n : ℕ) {ω : Ω} (hA : ω ∈ eventA P ℱ M a V t n) :
    qlim V t ω / 2 < ‖prodPhi P ℱ M a t n n ω‖ := by
  simp only [eventA, Set.mem_ofPred_eq] at hA
  have hq := qlim_pos (V := V) t ω
  have h1 : ‖(qlim V t ω : ℂ)‖ ≤ ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ +
      ‖prodPhi P ℱ M a t n n ω‖ := by
    have := norm_sub_le (prodPhi P ℱ M a t n n ω) (prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ))
    simp only [sub_sub_cancel] at this
    linarith [norm_sub_rev (prodPhi P ℱ M a t n n ω)
      (prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ))]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at h1
  linarith

/-- Solution lines 859–861: a.s. on `{V ≤ K} ∩ A_n(t)`, by monotonicity `|P_{n,k}(t)| ≥ q(t)/2`
for every `k ≤ n`, hence all the indicators `I_{n,k}^{(K)}`, `1 ≤ k ≤ n`, equal `1`. -/
theorem sol_q6_all_ind (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ω ∈ eventA P ℱ M a V t n →
      (∀ k ≤ n, qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖) ∧
      ∀ k ∈ Finset.Icc 1 n, indK P ℱ M a V K t n k ω = 1 := by
  filter_upwards [sol_q5_prodPhi_antitone (P := P) (ℱ := ℱ) (M := M) (a := a) t n]
    with ω hanti hV hA
  have hgt := sol_q6_prodPhi_gt t n hA
  have hall : ∀ k ≤ n, qlim V t ω / 2 ≤ ‖prodPhi P ℱ M a t n k ω‖ :=
    fun k hk => hgt.le.trans (hanti hk)
  refine ⟨hall, fun k hk => ?_⟩
  simp only [indK]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hV, hall k (Finset.mem_Icc.mp hk).2⟩)]

/-- Solution lines 863–865: a.s. on `{V ≤ K} ∩ A_n(t)`,
`Z_{n,n}^{(K)} = Π_{k=1}^n e^{itΔ_k/a_n}/φ_{n,k}(t) = e^{itM_n/a_n}/P_{n,n}(t)`. -/
theorem sol_q6_Z_eq (h : Setting P ℱ M a V) (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ω ∈ eventA P ℱ M a V t n →
      Zk P ℱ M a V K t n n ω =
          ∏ k ∈ Finset.Icc 1 n, charIncr M a t n k ω / phi P ℱ M a t n k ω ∧
        ∏ k ∈ Finset.Icc 1 n, charIncr M a t n k ω / phi P ℱ M a t n k ω =
          cexp ((t * M n ω / a n : ℝ) * I) / prodPhi P ℱ M a t n n ω := by
  filter_upwards [sol_q6_all_ind (P := P) (ℱ := ℱ) (M := M) (a := a) K t n,
    q6_identity h K t n] with ω hall hid hV hA
  have h1 : Zk P ℱ M a V K t n n ω =
      ∏ k ∈ Finset.Icc 1 n, charIncr M a t n k ω / phi P ℱ M a t n k ω := by
    unfold Zk
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [(hall hV hA).2 k hk]; simp
  refine ⟨h1, ?_⟩
  rw [← h1]
  have hP : prodPhi P ℱ M a t n n ω ≠ 0 := by
    intro h0
    have := sol_q6_prodPhi_gt t n hA
    rw [h0, norm_zero] at this
    linarith [qlim_pos (V := V) t ω]
  rw [eq_div_iff hP]
  exact ((hid hV hA).2).symm

/-- Solution lines 868–871: `H = Y 1_{V≤K} q(t)` is bounded and `ℱ_0`-measurable, and
`E(H Z_{n,n}^{(K)}) = E(H)` (martingale issued from `1`). -/
theorem sol_q6_H (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (n : ℕ) (Y : Ω → ℂ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    StronglyMeasurable[ℱ 0] (fun ω => Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        (qlim V t ω : ℂ)) ∧
      (∀ᵐ ω ∂P, ‖Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        (qlim V t ω : ℂ)‖ ≤ c) ∧
      ∫ ω, (Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ)) *
          Zk P ℱ M a V K t n n ω ∂P =
        ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ) ∂P := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  have hVs : MeasurableSet[ℱ 0] {ω | V ω ≤ K} := measurableSet_le h.V_measurable measurable_const
  have hm : StronglyMeasurable[ℱ 0] (fun ω => Y ω *
      ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ)) :=
    (hYm.mul (stronglyMeasurable_const.indicator hVs)).mul
      (Complex.measurable_ofReal.comp (h.measurable_qlim_filt t 0)).stronglyMeasurable
  have hb : ∀ᵐ ω ∂P, ‖Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
      (qlim V t ω : ℂ)‖ ≤ c := by
    filter_upwards [hYb, qlim_le_one h t] with ω h1 h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qlim_pos t ω)]
    have hi : ‖({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω)‖ ≤ 1 := by
      simp only [Set.indicator]; split_ifs <;> simp
    calc ‖Y ω‖ * ‖({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω)‖ * qlim V t ω
        ≤ c * 1 * 1 := mul_le_mul (mul_le_mul h1 hi (norm_nonneg _) hc) h2 (qlim_pos t ω).le (by positivity)
      _ = c := by ring
  exact ⟨hm, hb, integral_mul_Zk h hK t n _ hm c hb⟩

/-- Solution lines 873–874: a.s. on `{V ≤ K}`, `|Z_{n,n}^{(K)} q(t)| ≤ 2` (from
`|Z_{n,n}^{(K)}| ≤ 2/q(t)`). -/
theorem sol_q6_Zq_le (h : Setting P ℱ M a V) (K t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, V ω ≤ K → ‖Zk P ℱ M a V K t n n ω * (qlim V t ω : ℂ)‖ ≤ 2 := by
  filter_upwards [sol_q5_Z_norm_eq h K t n] with ω hω hV
  obtain ⟨r, -, -, hj⟩ := hω hV
  obtain ⟨h1, h2, -⟩ := hj n le_rfl
  have hq := qlim_pos (V := V) t ω
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, h1]
  rw [le_div_iff₀ hq] at h2
  exact h2

/-- Solution lines 874–881: the key bound of question 6,
`|E(Y 1_{V≤K} e^{itM_n/a_n}) - E(Y 1_{V≤K} q(t))|
  ≤ ‖Y‖_∞ (2e^{t²K/2} E|P_{n,n}(t) - q(t)| + 3 P(A_n(t)^c ∩ {V ≤ K}))`
(for every a.s. bound `c` of `|Y|`, in particular `c = ‖Y‖_∞`). -/
theorem sol_q6_bound (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (n : ℕ)
    (Y : Ω → ℂ) (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    ‖∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        cexp ((t * M n ω / a n : ℝ) * I) ∂P -
      ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ) ∂P‖ ≤
      c * (2 * Real.exp (t ^ 2 * K / 2) *
          ∫ ω, ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ ∂P +
        3 * P.real ((eventA P ℱ M a V t n)ᶜ ∩ {ω | V ω ≤ K})) := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  set B := 2 * Real.exp (t ^ 2 * K / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set ind : Ω → ℂ := {ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) with hinddef
  set W : Ω → ℂ := fun ω => Y ω * ind ω with hWdef
  have hVs : MeasurableSet[ℱ 0] {ω | V ω ≤ K} := measurableSet_le h.V_measurable measurable_const
  have hVs' : MeasurableSet {ω | V ω ≤ K} := measurableSet_le h.measurable_V measurable_const
  have hindm : StronglyMeasurable[ℱ 0] ind := stronglyMeasurable_const.indicator hVs
  have hWm' : Measurable W := ((hYm.mul hindm).mono (ℱ.le 0)).measurable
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
  set X : Ω → ℂ := fun ω => cexp ((t * M n ω / a n : ℝ) * I)
  have hXm : Measurable X := h.measurable_cexpM t n
  set Zn := Zk P ℱ M a V K t n n
  have hZm : Measurable Zn := h.measurable_Zk K t n n
  set Pn := prodPhi P ℱ M a t n n
  have hPm : Measurable Pn := measurable_prodPhi t n n
  have hZb := q5_Z_bound (P := P) (ℱ := ℱ) (M := M) (a := a) (V := V) K hK t n
  have hP1 := norm_prodPhi_le_one_ae (P := P) (ℱ := ℱ) (M := M) (a := a) t n
  set S : Set Ω := (eventA P ℱ M a V t n)ᶜ ∩ {ω | V ω ≤ K}
  have hAm : MeasurableSet (eventA P ℱ M a V t n) :=
    measurableSet_lt ((hPm.sub hqCm).norm) ((measurable_qlim h t).div_const 2)
  have hSm : MeasurableSet S := hAm.compl.inter hVs'
  -- E(W q) = E(W q Z_n) by the martingale property
  have hmid : ∫ ω, W ω * qC ω ∂P = ∫ ω, W ω * qC ω * Zn ω ∂P :=
    ((sol_q6_H h hK t n Y hYm hYb).2.2).symm
  have i1 : Integrable (fun ω => W ω * X ω) P :=
    integrable_of_bdd (hWm'.mul hXm).aestronglyMeasurable (c * 1)
      (by filter_upwards [hWb] with ω h1
          rw [norm_mul, norm_cexpM]; gcongr)
  have i2 : Integrable (fun ω => W ω * qC ω * Zn ω) P :=
    integrable_of_bdd ((hWm'.mul hqCm).mul hZm).aestronglyMeasurable (c * 1 * B)
      (by filter_upwards [hWb, hZb, hqC1] with ω h1 h2 h4
          rw [norm_mul, norm_mul]
          have := h2 n
          gcongr)
  have i3 : Integrable (fun ω => ‖Pn ω - qC ω‖) P :=
    (integrable_const (2 : ℝ)).mono' (hPm.sub hqCm).norm.aestronglyMeasurable
      (by filter_upwards [hP1, hqC1] with ω h3 h4
          rw [norm_norm]
          exact (norm_sub_le _ _).trans (by linarith [h3 n]))
  have hdiff : ∫ ω, Y ω * ind ω * X ω ∂P - ∫ ω, Y ω * ind ω * qC ω ∂P =
      ∫ ω, W ω * (X ω - Zn ω * qC ω) ∂P := by
    change ∫ ω, W ω * X ω ∂P - ∫ ω, W ω * qC ω ∂P = _
    rw [hmid, ← integral_sub i1 i2]
    congr 1; funext ω; ring
  change ‖∫ ω, Y ω * ind ω * X ω ∂P - ∫ ω, Y ω * ind ω * qC ω ∂P‖ ≤ _
  rw [hdiff]
  have hT : Integrable (fun ω => c * B * ‖Pn ω - qC ω‖ + S.indicator (fun _ => c * 3) ω) P :=
    (i3.const_mul _).add ((integrable_const _).indicator hSm)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((i1.sub i2).norm.congr ?_) hT ?_).trans (le_of_eq ?_)
  · exact .of_forall fun ω => by simp only [Pi.sub_apply]; congr 1; ring
  · filter_upwards [hWb, hZb, q6_identity h K t n, sol_q6_Zq_le h K t n] with ω h1 h2 h6 h7
    have hnn : 0 ≤ c * B * ‖Pn ω - qC ω‖ := by positivity
    by_cases hv : V ω ≤ K
    · by_cases hA : ω ∈ eventA P ℱ M a V t n
      · have hnS : ω ∉ S := fun hS => hS.1 hA
        rw [Set.indicator_of_notMem hnS, add_zero]
        have e : X ω - Zn ω * qC ω = Zn ω * (Pn ω - qC ω) := by
          change cexp ((t * M n ω / a n : ℝ) * I) - _ = _
          rw [(h6 hv hA).2]; ring
        rw [e]
        have := h2 n
        calc ‖W ω * (Zn ω * (Pn ω - qC ω))‖ = ‖W ω‖ * (‖Zn ω‖ * ‖Pn ω - qC ω‖) := by
              rw [norm_mul (W ω), norm_mul (Zn ω)]
          _ ≤ c * (B * ‖Pn ω - qC ω‖) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (by positivity) hc
          _ = _ := by ring
      · have hS : ω ∈ S := ⟨hA, hv⟩
        rw [Set.indicator_of_mem hS, norm_mul (W ω)]
        have : ‖X ω - Zn ω * qC ω‖ ≤ 3 := by
          refine (norm_sub_le _ _).trans ?_
          have := h7 hv
          rw [norm_cexpM]; linarith
        calc ‖W ω‖ * ‖X ω - Zn ω * qC ω‖ ≤ c * 3 := by gcongr
          _ ≤ _ := by linarith
    · have : W ω = 0 := by simp [W, ind, hv]
      rw [this, zero_mul, norm_zero]
      exact add_nonneg hnn (Set.indicator_nonneg (fun _ _ => by positivity) _)
  · rw [integral_add (i3.const_mul _) ((integrable_const _).indicator hSm),
      integral_const_mul, integral_indicator_const _ hSm, smul_eq_mul]
    ring

/-- Solution lines 884–885: the first term `2e^{t²K/2} E|P_{n,n}(t) - q(t)|` tends to `0`
(`L¹` convergence of question 4), and on `{V ≤ K}`, `q(t) ≥ e^{-t²K/2}` (pointwise). -/
theorem sol_q6_first_term (h : Setting P ℱ M a V) (K t : ℝ) :
    Tendsto (fun n => 2 * Real.exp (t ^ 2 * K / 2) *
        ∫ ω, ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ ∂P) atTop (𝓝 0) ∧
      ∀ ω, V ω ≤ K → Real.exp (-(t ^ 2 * K / 2)) ≤ qlim V t ω := by
  refine ⟨by simpa using (sol_q4_L1 h t).2.const_mul (2 * Real.exp (t ^ 2 * K / 2)),
    fun ω hV => ?_⟩
  simp only [qlim]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg t)])

/-- Solution lines 887–893: `P(A_n(t)^c ∩ {V ≤ K}) ≤ P(|P_{n,n}(t) - q(t)| ≥ ½ e^{-t²K/2})`,
and the right-hand side tends to `0` (convergence in probability of question 4). -/
theorem sol_q6_bad_event (h : Setting P ℱ M a V) (K t : ℝ) :
    (∀ n, P.real ((eventA P ℱ M a V t n)ᶜ ∩ {ω | V ω ≤ K}) ≤
        P.real {ω | Real.exp (-(t ^ 2 * K / 2)) / 2 ≤
          ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖}) ∧
      Tendsto (fun n => P.real {ω | Real.exp (-(t ^ 2 * K / 2)) / 2 ≤
          ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖}) atTop (𝓝 0) := by
  refine ⟨fun n => measureReal_mono fun ω hω => ?_, ?_⟩
  · obtain ⟨hA, hV⟩ := hω
    simp only [eventA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hA
    simp only [Set.mem_ofPred_eq] at hV ⊢
    have := (sol_q6_first_term h K t).2 ω hV
    linarith
  · exact (tendstoInMeasure_iff_measureReal_norm.mp (q4_prod_tendsto h taylorRemainderHyp_one t))
      _ (by positivity)

/-- Solution line 893 ("Cela prouve la convergence demandée"): question 6 derived from the three
previous steps, `E(Y 1_{V≤K} e^{itM_n/a_n}) → E(Y 1_{V≤K} q(t))`. -/
theorem sol_q6_limit (h : Setting P ℱ M a V) {K : ℝ} (hK : 0 < K) (t : ℝ) (Y : Ω → ℂ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    Tendsto (fun n => ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
        cexp ((t * M n ω / a n : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ) ∂P)) := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨hbad, hbadlim⟩ := sol_q6_bad_event h K t
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (sol_q6_bound h hK t n Y hYm hYb).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbad n)
      (by norm_num : (0 : ℝ) ≤ 3))) hc)) ?_
  simpa using (((sol_q6_first_term h K t).1.add (hbadlim.const_mul 3)).const_mul c)

/-! ## Solution of question 7 (lines 895–913) -/

/-- Solution lines 895–904: `|e^{itM_n/a_n}| ≤ 1` and `|q(t)| ≤ 1`, hence
`|E(Y e^{itM_n/a_n}) - E(Y q(t))| ≤ |E(Y 1_{V≤K} e^{itM_n/a_n}) - E(Y 1_{V≤K} q(t))|
  + 2‖Y‖_∞ P(V > K)`. -/
theorem sol_q7_trunc (h : Setting P ℱ M a V) (t K : ℝ) (n : ℕ) (Y : Ω → ℂ)
    (hYm : StronglyMeasurable[ℱ 0] Y) {c : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    (∀ ω, ‖cexp ((t * M n ω / a n : ℝ) * I)‖ ≤ 1) ∧ (∀ᵐ ω ∂P, ‖(qlim V t ω : ℂ)‖ ≤ 1) ∧
    ‖∫ ω, Y ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P - ∫ ω, Y ω * (qlim V t ω : ℂ) ∂P‖ ≤
      ‖∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
          cexp ((t * M n ω / a n : ℝ) * I) ∂P -
        ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ) ∂P‖ +
      2 * c * P.real {ω | K < V ω} := by
  have hc : 0 ≤ c := by obtain ⟨ω, hω⟩ := hYb.exists; exact (norm_nonneg _).trans hω
  have hYm' : Measurable Y := (hYm.mono (ℱ.le 0)).measurable
  have hX1 : ∀ ω, ‖cexp ((t * M n ω / a n : ℝ) * I)‖ ≤ 1 := fun ω => le_of_eq (norm_cexpM t n ω)
  have hq1 : ∀ᵐ ω ∂P, ‖(qlim V t ω : ℂ)‖ ≤ 1 := by
    filter_upwards [qlim_le_one h t] with ω hω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qlim_pos t ω)]; exact hω
  refine ⟨hX1, hq1, ?_⟩
  have e1 := norm_integral_sub_trunc_le h _ Y (h.measurable_cexpM t n) (.of_forall hX1) hYm' hc
    hYb K
  have e2 := norm_integral_sub_trunc_le h (fun ω => (qlim V t ω : ℂ)) Y
    (Complex.measurable_ofReal.comp (measurable_qlim h t)) hq1 hYm' hc hYb K
  set a1 := ∫ ω, Y ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P
  set a2 := ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) *
    cexp ((t * M n ω / a n : ℝ) * I) ∂P
  set a3 := ∫ ω, Y ω * ({ω | V ω ≤ K}.indicator (fun _ => (1 : ℂ)) ω) * (qlim V t ω : ℂ) ∂P
  set a4 := ∫ ω, Y ω * (qlim V t ω : ℂ) ∂P
  have h12 := norm_sub_le_norm_sub_add_norm_sub a1 a2 a4
  have h24 := norm_sub_le_norm_sub_add_norm_sub a2 a3 a4
  have e2' : ‖a3 - a4‖ ≤ c * P.real {ω | K < V ω} := by rw [norm_sub_rev]; exact e2
  linarith

/-! ## Solution of question 8 (lines 915–935) -/

/-- Solution lines 915–917: for `s ∈ ℝ`, `E|e^{isV_n} - e^{isV}| → 0`. -/
theorem sol_q8_charV (h : Setting P ℱ M a V) (s : ℝ) :
    Tendsto (fun n => ∫ ω, ‖cexp ((s * normBracket P ℱ M a n ω : ℝ) * I) -
      cexp ((s * V ω : ℝ) * I)‖ ∂P) atTop (𝓝 0) := by
  have hVm := h.measurable_V
  refine integral_tendsto_zero_of_bdd _ (c := 2) (by norm_num) (fun n => ?_)
    (fun n => .of_forall fun ω => ⟨norm_nonneg _, ?_⟩) ?_
  · have := measurable_normBracket P ℱ M a n
    fun_prop
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  · have hVV := tim_norm _ ((tim_sub_iff _ _).mp h.hV)
    refine tim_of_norm_le _ _ (Eventually.of_forall fun n => .of_forall fun ω => ?_)
      (tim_const_mul |s| _ hVV)
    simp only [norm_norm]
    refine (norm_cexp_sub_cexp_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, Real.norm_eq_abs]

/-- Solution lines 919–925: with `Y = e^{isV}` (bounded, `ℱ_0`-measurable),
`E(e^{itM_n/a_n + isV_n}) = E(e^{itM_n/a_n + isV}) + o(1)` and
`E(e^{itM_n/a_n + isV}) → E(e^{isV - t²V/2})`. -/
theorem sol_q8_joint (h : Setting P ℱ M a V) (t s : ℝ) :
    Tendsto (fun n => (∫ ω, cexp (((t * (M n ω / a n) + s * normBracket P ℱ M a n ω : ℝ)) * I) ∂P)
        - ∫ ω, cexp (((t * (M n ω / a n) + s * V ω : ℝ)) * I) ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, cexp (((t * (M n ω / a n) + s * V ω : ℝ)) * I) ∂P) atTop
        (𝓝 (∫ ω, cexp ((s * V ω : ℝ) * I - (t ^ 2 * V ω / 2 : ℝ)) ∂P)) := by
  have hVm := h.measurable_V
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (sol_q8_charV h s)
    have hMm := h.measurable_M n
    have hNm := measurable_normBracket P ℱ M a n
    have i1 : Integrable (fun ω => cexp (((t * (M n ω / a n) +
        s * normBracket P ℱ M a n ω : ℝ)) * I)) P :=
      integrable_of_bdd (by fun_prop) 1 (.of_forall fun ω => le_of_eq
        (Complex.norm_exp_ofReal_mul_I _))
    have i2 : Integrable (fun ω => cexp (((t * (M n ω / a n) + s * V ω : ℝ)) * I)) P :=
      integrable_of_bdd (by fun_prop) 1 (.of_forall fun ω => le_of_eq
        (Complex.norm_exp_ofReal_mul_I _))
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e : cexp (((t * (M n ω / a n) + s * normBracket P ℱ M a n ω : ℝ)) * I) -
        cexp (((t * (M n ω / a n) + s * V ω : ℝ)) * I) =
        (cexp ((s * normBracket P ℱ M a n ω : ℝ) * I) - cexp ((s * V ω : ℝ) * I)) *
          cexp ((t * (M n ω / a n) : ℝ) * I) := by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      push_cast; ring_nf
    dsimp only
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · set Y : Ω → ℂ := fun ω => cexp ((s * V ω : ℝ) * I)
    have hYm : StronglyMeasurable[ℱ 0] Y :=
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (measurable_const.mul h.V_measurable)).mul_const I)).stronglyMeasurable
    have h7 := q7_limit h t Y hYm (c := 1) (.of_forall fun ω => le_of_eq
      (Complex.norm_exp_ofReal_mul_I _))
    have e1 : (fun n => ∫ ω, cexp (((t * (M n ω / a n) + s * V ω : ℝ)) * I) ∂P) =
        fun n => ∫ ω, Y ω * cexp ((t * M n ω / a n : ℝ) * I) ∂P := by
      funext n; refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Y]; rw [← Complex.exp_add]; push_cast; ring_nf
    have e2 : (∫ ω, cexp ((s * V ω : ℝ) * I - (t ^ 2 * V ω / 2 : ℝ)) ∂P) =
        ∫ ω, Y ω * (Real.exp (-(t ^ 2 * V ω / 2)) : ℂ) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Y]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    rw [e1, e2]; exact h7

/-! ## Solution of question 9 (lines 938–948) -/

/-- Solution lines 938–939: `(x, v) ↦ x/√v` is continuous on `ℝ × (0, ∞)`. -/
theorem sol_q9_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => p.1 / Real.sqrt p.2) {p | 0 < p.2} :=
  ContinuousOn.div continuousOn_fst (Real.continuous_sqrt.comp_continuousOn continuousOn_snd)
    fun _ hp => (Real.sqrt_pos.mpr hp).ne'

/-- Solution lines 942–944: `M_n/√⟨M⟩_n = (M_n/a_n)/√V_n` (for `n ≥ 1`, everywhere; both sides
are `0` in Lean when `⟨M⟩_n ≤ 0`). -/
theorem sol_q9_ratio_eq (h : Setting P ℱ M a V) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    M n ω / Real.sqrt (bracket P ℱ M n ω) =
      (M n ω / a n) / Real.sqrt (normBracket P ℱ M a n ω) := by
  have ha := h.a_pos n hn
  have hsq : Real.sqrt (normBracket P ℱ M a n ω) = Real.sqrt (bracket P ℱ M n ω) / a n := by
    rw [normBracket, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ha.le]
  rw [hsq]
  by_cases hb : Real.sqrt (bracket P ℱ M n ω) = 0
  · simp [hb]
  · field_simp

/-- Solution line 948: the value chosen on `{V_n = 0}` has no effect on the limit, since
`P(V_n = 0) → 0` when `V > 0` a.s. (the limit theorem itself, valid for an arbitrary convention,
is `q9_self_normalized`). -/
theorem sol_q9_prob_zero_tendsto (h : Setting P ℱ M a V) (hVpos : ∀ᵐ ω ∂P, 0 < V ω) :
    Tendsto (fun n => P.real {ω | normBracket P ℱ M a n ω = 0}) atTop (𝓝 0) :=
  squeeze_zero (fun n => measureReal_nonneg)
    (fun n => measureReal_mono fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le)
    (prob_normBracket_nonpos_tendsto h hVpos)

end Steps

end ProSto.Exams.P2627Ex5
