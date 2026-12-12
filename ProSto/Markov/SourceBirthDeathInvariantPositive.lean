import ProSto.Markov.SourceBirthDeathRecurrence
import ProSto.Markov.SourceBirthDeathPositiveRecurrenceCriterion

/-! Birth-and-death chains on ℕ, ch-markov.tex lines 3949–3956: the invariant
measures are characterized by `μ(0)p(0)⋯p(x)=μ(x+1)q(1)⋯q(x+1)`, and the
chain is positive recurrent iff `∑_x 1/(γ(x)p(x)) < ∞`. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Column action `∑_x μ(x)P(x,y)`. -/
theorem birthDeathKernel_column_action {p q r : ℕ → ℝ} (w : ℕ → ℝ≥0∞) (y : ℕ) :
    ∑' x, birthDeathKernel p q r x y * w x =
      (if y = 0 then 0 else ENNReal.ofReal (p (y - 1)) * w (y - 1)) +
        ENNReal.ofReal (r y) * w y + ENNReal.ofReal (q (y + 1)) * w (y + 1) := by
  simp only [birthDeathKernel, add_mul, ite_mul, zero_mul, tsum_add]
  have e1 : (∑' x : ℕ, if y + 1 = x then ENNReal.ofReal (q x) * w x else 0) =
      ENNReal.ofReal (q (y + 1)) * w (y + 1) := by
    rw [tsum_eq_single (y + 1)]
    · simp
    · intro b hb; simp [Ne.symm hb]
  have e2 : (∑' x : ℕ, if y = x then ENNReal.ofReal (r x) * w x else 0) = ENNReal.ofReal (r y) * w y := by
    rw [tsum_eq_single y]
    · simp
    · intro b hb; simp [Ne.symm hb]
  have e3 : (∑' x : ℕ, if y = x + 1 then ENNReal.ofReal (p x) * w x else 0) =
      (if y = 0 then 0 else ENNReal.ofReal (p (y - 1)) * w (y - 1)) := by
    cases y with
    | zero => simp
    | succ k =>
      rw [tsum_eq_single k]
      · simp
      · intro b hb; simp [show k ≠ b from Ne.symm hb]
  rw [e1, e2, e3]
  ring

private theorem ofReal_three {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) (x : ℕ) :
    ENNReal.ofReal (q x) + ENNReal.ofReal (r x) + ENNReal.ofReal (p x) = 1 := by
  rw [← ENNReal.ofReal_add (h.q_nonneg x) (h.r_nonneg x),
    ← ENNReal.ofReal_add (add_nonneg (h.q_nonneg x) (h.r_nonneg x)) (h.p_nonneg x),
    show q x + r x + p x = p x + q x + r x by ring, h.sum_one x, ENNReal.ofReal_one]

/-- Invariance is equivalent to the edge balance `w(x)p(x)=w(x+1)q(x+1)`
for finite weights. -/
theorem birthDeath_invariant_iff_flux {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (w : ℕ → ℝ≥0∞) (hw : ∀ x, w x ≠ ⊤) :
    InvariantENNWeight (birthDeathKernel p q r) w ↔
      ∀ x, w x * ENNReal.ofReal (p x) = w (x + 1) * ENNReal.ofReal (q (x + 1)) := by
  have hsplit (x : ℕ) : w x = ENNReal.ofReal (q x) * w x + ENNReal.ofReal (r x) * w x +
      ENNReal.ofReal (p x) * w x := by
    rw [← add_mul, ← add_mul, ofReal_three h x, one_mul]
  have hfin (a : ℝ) (x : ℕ) : ENNReal.ofReal a * w x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw x)
  constructor
  · intro hinv x
    induction x with
    | zero =>
      have c := hinv 0
      rw [birthDeathKernel_column_action, ite_eq_left rfl, zero_add] at c
      conv_rhs at c => rw [hsplit 0]
      simp only [h.q_zero, ENNReal.ofReal_zero, zero_mul, zero_add] at c
      have := (ENNReal.add_right_inj (hfin _ 0)).1 c
      rw [mul_comm (w 0), mul_comm (w (0 + 1))]
      exact this.symm
    | succ k ih =>
      have c := hinv (k + 1)
      rw [birthDeathKernel_column_action, ite_eq_right (by omega), Nat.add_sub_cancel] at c
      conv_rhs at c => rw [hsplit (k + 1)]
      rw [mul_comm (ENNReal.ofReal (p k)), ih, mul_comm (w (k + 1))] at c
      have := (ENNReal.add_right_inj (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩)).1 c
      rw [mul_comm (w (k + 1)), mul_comm (w (k + 1 + 1))]
      exact this.symm
  · intro hflux y
    cases y with
    | zero =>
      rw [birthDeathKernel_column_action, ite_eq_left rfl, zero_add]
      conv_rhs => rw [hsplit 0]
      simp only [h.q_zero, ENNReal.ofReal_zero, zero_mul, zero_add]
      rw [mul_comm (ENNReal.ofReal (q (0 + 1))), ← hflux 0, mul_comm (w 0)]
    | succ k =>
      rw [birthDeathKernel_column_action, ite_eq_right (by omega), Nat.add_sub_cancel]
      conv_rhs => rw [hsplit (k + 1)]
      rw [mul_comm (ENNReal.ofReal (p k)), hflux k, mul_comm (ENNReal.ofReal (q (k + 1 + 1))),
        ← hflux (k + 1)]
      ring

/-- Lines 3949–3951: a measure `μ` on ℕ with finite atoms is invariant iff
`μ(0)p(0)⋯p(x)=μ(x+1)q(1)⋯q(x+1)` for all `x≥0` (`q>0` on ℕ*); in particular
`μ` is an invariant measure of the chapter (nonzero, finite atoms) iff
`μ≠0` and these identities hold. -/
theorem birthDeath_invariant_measure_iff {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hq : ∀ x, 0 < x → 0 < q x) (μ : Measure ℕ) (hμ : ∀ x, μ {x} ≠ ⊤) :
    (InvariantENNWeight (birthDeathKernel p q r) (fun x => μ {x}) ↔
      ∀ x, μ {0} * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (p i) =
        μ {x + 1} * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (q (i + 1))) ∧
    (chapterInvariantMeasure (birthDeathKernel p q r) μ ↔
      μ ≠ 0 ∧ ∀ x, μ {0} * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (p i) =
        μ {x + 1} * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (q (i + 1))) := by
  let w : ℕ → ℝ≥0∞ := fun x => μ {x}
  have hflux := birthDeath_invariant_iff_flux h w hμ
  have hprod : (∀ x, w x * ENNReal.ofReal (p x) = w (x + 1) * ENNReal.ofReal (q (x + 1))) ↔
      ∀ x, w 0 * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (p i) =
        w (x + 1) * ∏ i ∈ Finset.range (x + 1), ENNReal.ofReal (q (i + 1)) := by
    constructor
    · intro hf x
      induction x with
      | zero => simpa using hf 0
      | succ k ih =>
        rw [Finset.prod_range_succ (fun i => ENNReal.ofReal (p i)) (k + 1), ← mul_assoc, ih,
          Finset.prod_range_succ (fun i => ENNReal.ofReal (q (i + 1))) (k + 1)]
        calc _ = (w (k + 1) * ENNReal.ofReal (p (k + 1))) *
              ∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1)) := by ring
          _ = (w (k + 1 + 1) * ENNReal.ofReal (q (k + 1 + 1))) *
              ∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1)) := by rw [hf (k + 1)]
          _ = _ := by ring
    · intro hp x
      cases x with
      | zero => simpa using hp 0
      | succ k =>
        have h1 := hp k
        have h2 := hp (k + 1)
        rw [Finset.prod_range_succ, Finset.prod_range_succ (fun i => ENNReal.ofReal (q (i + 1))),
          ← mul_assoc, h1] at h2
        have hQ : (∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i _ => (ENNReal.ofReal_pos.mpr (hq (i + 1) (by omega))).ne')
        have hQt : (∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1))) ≠ ⊤ :=
          ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
        have e : (∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1))) * (w (k + 1) * ENNReal.ofReal (p (k + 1))) =
            (∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1))) *
              (w (k + 1 + 1) * ENNReal.ofReal (q (k + 1 + 1))) := by
          calc _ = w (k + 1) * (∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (q (i + 1))) * ENNReal.ofReal (p (k + 1)) := by ring
            _ = _ := h2
            _ = _ := by ring
        exact (ENNReal.mul_right_inj hQ hQt).1 e
  have hiff := hflux.trans hprod
  refine ⟨hiff, ?_⟩
  constructor
  · rintro ⟨hne, _, hinv⟩
    exact ⟨hne, hiff.1 hinv⟩
  · rintro ⟨hne, hp⟩
    exact ⟨hne, hμ, hiff.2 hp⟩

private theorem summable_iff_ofReal_tsum_ne_top (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Summable g ↔ (∑' x, ENNReal.ofReal (g x)) ≠ ⊤ := by
  have e : (fun x => ENNReal.ofReal (g x)) = fun x => ((g x).toNNReal : ℝ≥0∞) := rfl
  rw [e, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (hg _)]

/-- Lines 3951–3956: by `th:inv-irr-pos` (through the accepted product
criterion, which also gives the detailed-balance invariant measure), `P` is
positive recurrent iff `∑_x 1/(γ(x)p(x)) < ∞`. -/
theorem birthDeath_positive_recurrence_criterion {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < x → 0 < q x) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    (∀ x, (chapterPositiveRecurrent K hK x ↔
      (∑' y, ENNReal.ofReal (1 / (birthDeathGamma p q y * p y))) < ⊤)) ∧
    (∀ x, (chapterPositiveRecurrent K hK x ↔ Summable (fun y => 1 / (birthDeathGamma p q y * p y)))) ∧
    SourceDetailedBalance (birthDeathProductWeight K) K ∧
    chapterInvariantMeasure K (Measure.sum (fun n => birthDeathProductWeight K n • Measure.dirac n)) := by
  intro K hK
  have hp' : ∀ x, 0 < x → 0 < p x := fun x _ => hp x
  have hu : ∀ i, 0 < K i (i + 1) := fun i => by
    have e : i + 1 + 1 ≠ i := by omega
    simp [K, birthDeathKernel_cases, e, ENNReal.ofReal_pos.mpr (hp i)]
  have hd : ∀ i, 0 < K (i + 1) i := fun i => by
    simp [K, birthDeathKernel_cases, ENNReal.ofReal_pos.mpr (hq (i + 1) (by omega))]
  have hnear := (birthDeath_nearest_neighbor_characterization).1 p q r
  have crit := birth_death_product_recurrence_criterion K hK hu hd hnear
  let f : ℕ → ℝ := fun y => 1 / (birthDeathGamma p q y * p y)
  have hf0 (y : ℕ) : 0 ≤ f y :=
    (one_div_pos.mpr (mul_pos (birthDeathGamma_pos p q hp' hq y) (hp y))).le
  -- the product weight equals p(0) f(n)
  have hreal (n : ℕ) : p 0 * f n = ∏ i ∈ Finset.range n, p i / q (i + 1) := by
    induction n with
    | zero => simp [f, birthDeathGamma_zero, (hp 0).ne']
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]
      simp only [f]
      rw [birthDeathGamma_succ p q hp']
      have := birthDeathGamma_pos p q hp' hq n
      have := hp n; have := hp (n + 1); have := hq (n + 1) (by omega)
      field_simp
  have hw (n : ℕ) : birthDeathProductWeight K n = ENNReal.ofReal (p 0) * ENNReal.ofReal (f n) := by
    unfold birthDeathProductWeight
    rw [← ENNReal.ofReal_mul (hp 0).le, hreal, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => div_nonneg (h.p_nonneg i) (h.q_nonneg _))]
    apply Finset.prod_congr rfl
    intro i _
    simp only [K, birthDeathKernel_cases]
    have e1 : ¬ (i + 1 + 1 = i) := by omega
    have e2 : ¬ (i + 1 = i) := by omega
    simp only [e1, e2, ite_false, ite_true]
    rw [ENNReal.ofReal_div_of_pos (hq (i + 1) (by omega))]
  have hsum : (∑' n, birthDeathProductWeight K n) = ENNReal.ofReal (p 0) * ∑' n, ENNReal.ofReal (f n) := by
    simp_rw [hw]; exact ENNReal.tsum_mul_left
  have hfinite : (∑' n, birthDeathProductWeight K n) < ⊤ ↔ (∑' n, ENNReal.ofReal (f n)) < ⊤ := by
    rw [hsum]
    constructor
    · intro hlt
      rw [lt_top_iff_ne_top] at hlt ⊢
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hp 0)).ne'] at hlt
      exact hlt rfl
    · intro hlt
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
  obtain ⟨_, _, hdb, hinv, _, hpos, _⟩ := crit
  have h1 : ∀ x, chapterPositiveRecurrent K hK x ↔ (∑' y, ENNReal.ofReal (f y)) < ⊤ :=
    fun x => (hpos x).trans hfinite
  refine ⟨h1, fun x => (h1 x).trans ?_, hdb, hinv⟩
  rw [summable_iff_ofReal_tsum_ne_top f hf0, lt_top_iff_ne_top]

end ProSto.Markov
