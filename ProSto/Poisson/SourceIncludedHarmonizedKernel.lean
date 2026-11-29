import ProSto.Poisson.SourceCtmcCaracLTheorem

/-! Source bindings for remark `choix-La-Q` of ch-poisson.tex (lines
1742–1775): non-uniqueness of the factorization `Q = D_λ(P − I)`, the included
kernel and included chain, and the harmonized (uniformized) kernel.

`Q` is a conservative generator: off-diagonal entries `≥ 0` and rows summing
to `0` (`HasSum (Q x) 0`).  The included choice `λ = −diag Q` has `λ(z) = 0`
at absorbing states `z`; the accepted construction requires strictly positive
clock rates, so the course's convention "a clock of rate zero never rings"
(line 1761) is represented by an arbitrary positive rate at absorbing states
(irrelevant for the path law, as proved here) together with the convention
clock `sourceIncludedConventionClock`, which is `∞` after absorption. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-! ### Non-uniqueness (lines 1743–1745) -/

/-- Lines 1743–1745: the factorization `Q = D_λ(P − I)` is not unique: for
every positive rate `λ` and stochastic `P`, the pair `(2λ, (P + I)/2)` is a
different factorization (stochastic kernel, different rates) of the same `Q`. -/
theorem source_generator_factorization_not_unique (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    let K' : E → E → ℝ≥0∞ := fun x y => (K x y + if y = x then 1 else 0) / 2
    (∀ x, ∑' y, K' x y = 1) ∧ (∀ x, 2 * rate x ≠ rate x) ∧
    sourceCtmcGenerator (fun x => 2 * rate x) K' = sourceCtmcGenerator rate K := by
  intro K'
  have hKfin (x y : E) : K x y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hK x) ▸ ENNReal.le_tsum y)
  refine ⟨fun x => ?_, fun x => by linarith [hr x], ?_⟩
  · simp only [K', div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, hK x, tsum_ite_eq]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · funext x y
    unfold sourceCtmcGenerator
    simp only [K']
    have hden : ((K x y + if y = x then 1 else 0) / 2).toReal =
        ((K x y).toReal + if y = x then 1 else 0) / 2 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_add (hKfin x y) (by split_ifs <;> simp)]
      split_ifs <;> simp
    rw [hden]
    ring

/-! ### Included kernel (lines 1745–1767) -/

theorem sourceQ_conservative_diag_nonpos (Q : E → E → ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hrow : ∀ x, HasSum (Q x) 0) (x : E) : Q x x ≤ 0 := by
  by_contra! hpos
  have hnon (y : E) : 0 ≤ Q x y := by
    by_cases hy : x = y
    · subst y; exact hpos.le
    · exact hoff x y hy
  have hle := (hrow x).summable.le_tsum x (fun j _ => hnon j)
  rw [(hrow x).tsum_eq] at hle
  linarith

theorem sourceQ_conservative_row_zero (Q : E → E → ℝ) (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hrow : ∀ x, HasSum (Q x) 0) (x : E) (hx : Q x x = 0) (y : E) : Q x y = 0 := by
  have hnon (y : E) : 0 ≤ Q x y := by
    by_cases hy : x = y
    · subst y; rw [hx]
    · exact hoff x y hy
  have h := (hasSum_zero_iff_of_nonneg hnon).mp (hrow x)
  exact congrFun h y

/-- The included kernel of `Q` (display of lines 1748–1755). -/
def sourceIncludedKernel (Q : E → E → ℝ) (x y : E) : ℝ :=
  if x = y then (if Q x x < 0 then 0 else 1)
  else (if Q x x < 0 then -Q x y / Q x x else 0)

/-- Lines 1745–1755: with `λ = −diag Q` and `P` the included kernel, `P` is a
stochastic matrix (nonnegative rows summing to one) and `Q = D_λ(P − I)`. -/
theorem source_included_kernel_factorization (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) :
    (∀ x y, 0 ≤ sourceIncludedKernel Q x y) ∧
    (∀ x, HasSum (sourceIncludedKernel Q x) 1) ∧
    (∀ x, 0 ≤ -Q x x) ∧
    (∀ x y, Q x y = (-Q x x) * (sourceIncludedKernel Q x y - if x = y then 1 else 0)) := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow
  refine ⟨fun x y => ?_, fun x => ?_, fun x => by linarith [hd x], fun x y => ?_⟩
  · unfold sourceIncludedKernel
    split_ifs with h1 h2 h3 <;> try norm_num
    exact div_nonneg_of_nonpos (by linarith [hoff x y h1]) h3.le
  · by_cases hq : Q x x < 0
    · have h1 : HasSum (fun y => Q x y - if y = x then Q x x else 0) (0 - Q x x) :=
        (hrow x).sub (hasSum_ite_eq x (Q x x))
      have h2 := h1.div_const (-Q x x)
      rw [zero_sub, div_self (by linarith)] at h2
      convert h2 using 1
      funext y
      unfold sourceIncludedKernel
      by_cases hy : x = y
      · subst hy; simp [hq]
      · simp only [hy, ↓reduceIte, hq, Ne.symm hy, sub_zero]
        rw [neg_div, div_neg]
    · have hx : Q x x = 0 := le_antisymm (hd x) (not_lt.mp hq)
      convert hasSum_ite_eq x (1 : ℝ) using 1
      funext y
      unfold sourceIncludedKernel
      by_cases hy : x = y
      · subst hy; simp [hq]
      · simp [hy, hq, Ne.symm hy]
  · by_cases hq : Q x x < 0
    · unfold sourceIncludedKernel
      by_cases hy : x = y
      · subst hy; simp [hq]
      · simp only [hy, ↓reduceIte, hq, sub_zero]
        field_simp
        exact (mul_div_cancel_right₀ _ hq.ne).symm
    · have hx : Q x x = 0 := le_antisymm (hd x) (not_lt.mp hq)
      rw [sourceQ_conservative_row_zero Q hoff hrow x hx y, hx]
      simp

/-- Lines 1756–1763: the diagonal of the included kernel consists of `0`s and
`1`s, the `1`s being exactly the absorbing states (`Q(x,x) = 0`); off an
absorbing state the included kernel never stays put. -/
theorem source_included_kernel_diagonal (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) (x : E) :
    (sourceIncludedKernel Q x x = 0 ∨ sourceIncludedKernel Q x x = 1) ∧
    (sourceIncludedKernel Q x x = 1 ↔ Q x x = 0) ∧
    (Q x x ≠ 0 → sourceIncludedKernel Q x x = 0) ∧
    (Q x x = 0 → ∀ y, y ≠ x → sourceIncludedKernel Q x y = 0) := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow x
  unfold sourceIncludedKernel
  refine ⟨by simp only [↓reduceIte]; split_ifs <;> simp, ?_, fun h => by simp [lt_of_le_of_ne hd h], fun h y hy => ?_⟩
  · constructor
    · intro h1; by_contra h2
      simp [lt_of_le_of_ne hd h2] at h1
    · intro h; simp [h]
  · simp [Ne.symm hy, h]

/-- The `ℝ≥0∞` version of the included kernel, as a transition kernel. -/
def sourceIncludedKernelENN (Q : E → E → ℝ) (x y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (sourceIncludedKernel Q x y)

theorem sourceIncludedKernelENN_row_sum (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) (x : E) :
    ∑' y, sourceIncludedKernelENN Q x y = 1 := by
  obtain ⟨hn, hs, -, -⟩ := source_included_kernel_factorization Q hoff hrow
  unfold sourceIncludedKernelENN
  rw [← ENNReal.ofReal_tsum_of_nonneg (hn x) (hs x).summable, (hs x).tsum_eq, ENNReal.ofReal_one]

/-- Generator of any construction whose kernel is the included kernel and
whose rates equal `−Q(x,x)` on non-absorbing states: it is `Q`. -/
theorem source_included_generator_eq (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) (rate : E → ℝ)
    (hrate : ∀ x, Q x x ≠ 0 → rate x = -Q x x) :
    sourceCtmcGenerator rate (sourceIncludedKernelENN Q) = Q := by
  obtain ⟨hn, -, -, hfac⟩ := source_included_kernel_factorization Q hoff hrow
  funext x y
  unfold sourceCtmcGenerator sourceIncludedKernelENN
  rw [ENNReal.toReal_ofReal (hn x y)]
  by_cases hq : Q x x = 0
  · rw [sourceQ_conservative_row_zero Q hoff hrow x hq y]
    have hd := (source_included_kernel_diagonal Q hoff hrow x)
    by_cases hy : y = x
    · subst hy; rw [hd.2.1.mpr hq]; simp
    · rw [hd.2.2.2 hq y hy]; simp [hy]
  · rw [hrate x hq, hfac x y]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]

/-- Lines 1758–1760: the value of `λ(z)` at absorbing states `z` has no
impact on the law of the trajectories: two constructions with the included
kernel, the same initial law, and rates `−Q(x,x)` at non-absorbing states have
the same path law, whatever their (positive) rates at absorbing states. -/
theorem source_included_absorbing_rate_irrelevant (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (C : SourceCtmcOriginalConstruction Ω E) (D : SourceCtmcOriginalConstruction Ω' E)
    (hC : C.chain.transition = sourceIncludedKernelENN Q)
    (hD : D.chain.transition = sourceIncludedKernelENN Q)
    (hCr : ∀ x, Q x x ≠ 0 → C.rate x = -Q x x) (hDr : ∀ x, Q x x ≠ 0 → D.rate x = -Q x x)
    (hν : C.chain.initialLaw = D.chain.initialLaw) :
    C.generator = Q ∧ D.generator = Q ∧
    C.chain.measure.map C.path = D.chain.measure.map D.path := by
  have hgC : C.generator = Q := by
    unfold SourceCtmcOriginalConstruction.generator; rw [hC]
    exact source_included_generator_eq Q hoff hrow C.rate hCr
  have hgD : D.generator = Q := by
    unfold SourceCtmcOriginalConstruction.generator; rw [hD]
    exact source_included_generator_eq Q hoff hrow D.rate hDr
  exact ⟨hgC, hgD, source_carac_L_path_law_only_Q C D hν (hgC.trans hgD.symm)⟩

/-- Lines 1756–1758: the included chain jumps at each step to a different
state, unless the current state is absorbing (in which case it stays there):
almost surely, for every `k`, `Z_{k+1} ≠ Z_k` if `Q(Z_k,Z_k) ≠ 0` and
`Z_{k+1} = Z_k` if `Q(Z_k,Z_k) = 0`. -/
theorem source_included_chain_moves (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (S : ProSto.Markov.SourceMarkovProcess Ω E) (hS : S.transition = sourceIncludedKernelENN Q) :
    ∀ᵐ ω ∂S.measure, ∀ k,
      (Q (S.trajectory ω k) (S.trajectory ω k) ≠ 0 → S.trajectory ω (k+1) ≠ S.trajectory ω k) ∧
      (Q (S.trajectory ω k) (S.trajectory ω k) = 0 → S.trajectory ω (k+1) = S.trajectory ω k) := by
  filter_upwards [ProSto.Markov.sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω k
  have hpos := hω k
  rw [hS] at hpos
  set x := S.trajectory ω k
  have hd := source_included_kernel_diagonal Q hoff hrow x
  refine ⟨fun hq heq => ?_, fun hq => ?_⟩
  · rw [heq] at hpos
    simp [sourceIncludedKernelENN, hd.2.2.1 hq] at hpos
  · by_contra hne
    simp [sourceIncludedKernelENN, hd.2.2.2 hq _ hne] at hpos

/-- Deterministic step: if a path never stays put off absorbing states and
stays put on them, its `n`-th change index is `n` while no absorbing state has
been visited before `n`, and `∞` otherwise. -/
theorem sourceCtmcEmbeddedIndex_of_included_moves (p : E → Prop) (z : ℕ → E)
    (hmove : ∀ k, p (z k) → z (k+1) ≠ z k) (hstay : ∀ k, ¬ p (z k) → z (k+1) = z k) (n : ℕ) :
    sourceCtmcEmbeddedIndex z n = if ∀ j, j < n → p (z j) then (n : WithTop ℕ) else ⊤ := by
  have hchg (j : ℕ) : z (j+1) ≠ z j ↔ p (z j) :=
    ⟨fun h => by by_contra hp; exact h (hstay j hp), hmove j⟩
  have hcount (m : ℕ) : sourceCtmcChangeCount z m = ((Finset.range m).filter (fun j => p (z j))).card := by
    unfold sourceCtmcChangeCount
    congr 1
    exact Finset.filter_congr (fun j _ => hchg j)
  split_ifs with hall
  · apply sourceCtmcWithTopNat_eq_of_le_iff
    intro m
    rw [sourceCtmcEmbeddedIndex_le_iff, Nat.cast_le]
    constructor
    · intro h; by_contra hm; push Not at hm
      have := sourceCtmcChangeCount_le z m; omega
    · intro hm
      have hn : sourceCtmcChangeCount z n = n := by
        rw [hcount, Finset.filter_true_of_mem (fun j hj => hall j (Finset.mem_range.mp hj)),
          Finset.card_range]
      exact hn ▸ sourceCtmcChangeCount_monotone z hm
  · push Not at hall
    obtain ⟨j0, hj0, hp0⟩ := hall
    have habs : ∀ i, j0 ≤ i → ¬ p (z i) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hp0
      | succ i hi ih => rw [hstay i ih]; exact ih
    apply sourceCtmcWithTopNat_eq_of_le_iff
    intro m
    rw [sourceCtmcEmbeddedIndex_le_iff]
    have hlt : sourceCtmcChangeCount z m < n := by
      rw [hcount]
      calc ((Finset.range m).filter (fun j => p (z j))).card ≤ (Finset.range j0).card := by
            apply Finset.card_le_card
            intro j hj
            rw [Finset.mem_filter, Finset.mem_range] at hj
            rw [Finset.mem_range]
            by_contra h; push Not at h; exact habs j h hj.2
        _ = j0 := Finset.card_range j0
        _ < n := hj0
    constructor
    · intro h; omega
    · intro h; exact absurd (top_le_iff.mp h) (WithTop.natCast_ne_top m)

/-- The course's exponential times `T_n` for the included choice with the
convention that a clock of rate zero never rings: `T_n` is the sum of the
first `n` holding times while no absorbing state has been visited, and `∞`
afterwards. -/
def sourceIncludedConventionClock (Q : E → E → ℝ) (C : SourceCtmcOriginalConstruction Ω E)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if ∀ j, j < n → Q (C.chain.trajectory ω j) (C.chain.trajectory ω j) ≠ 0 then
    ENNReal.ofReal (sourcePoissonArrival
      (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) n)
  else ∞

/-- Lines 1763–1767: with the included choice of `(λ, P)`, the sequence of
exponential times `T_n` of the construction coincides almost surely with the
sequence of jump times `S_n` of `(X_t)`. -/
theorem source_included_clock_eq_jump_times (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (C : SourceCtmcOriginalConstruction Ω E) (hC : C.chain.transition = sourceIncludedKernelENN Q)
    (hCr : ∀ x, Q x x ≠ 0 → C.rate x = -Q x x) :
    C.generator = Q ∧
    ∀ᵐ ω ∂C.chain.measure, ∀ n, sourceIncludedConventionClock Q C n ω = sourceGenJumpTime C n ω := by
  refine ⟨?_, ?_⟩
  · unfold SourceCtmcOriginalConstruction.generator; rw [hC]
    exact source_included_generator_eq Q hoff hrow C.rate hCr
  let _ := C.chain.probability
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae C.chain C.waits C.rate C.rate_pos
    C.wait_law C.nonexplosion, source_included_chain_moves Q hoff hrow C.chain hC] with ω he hmv n
  simp only [sourceGenJumpTime, he]
  change _ = sourceCtmcClockAt _ (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n)
  rw [sourceCtmcEmbeddedIndex_of_included_moves (fun x => Q x x ≠ 0) (C.chain.trajectory ω)
    (fun k hk => (hmv k).1 hk) (fun k hk => (hmv k).2 (not_not.mp hk)) n]
  unfold sourceIncludedConventionClock
  split_ifs <;> rfl

/-! ### Harmonized kernel (lines 1768–1775) -/

/-- The harmonized kernel `P = I + Q/c`. -/
def sourceHarmonizedKernel (Q : E → E → ℝ) (c : ℝ) (x y : E) : ℝ :=
  (if x = y then 1 else 0) + Q x y / c

/-- Lines 1768–1774: a constant-rate factorization `Q = c(P − I)` with
`c = sup_x −Q(x,x)` exists when this supremum is finite: for `c > 0` the
harmonized kernel is stochastic and `Q = c(P_h − I)`; when `c = 0` (all states
absorbing) `Q = 0 = 0·(P − I)` for every stochastic `P`.  Conversely, a
constant-rate factorization forces the exit rates `−Q(x,x)` to be bounded
(by `c`), so it is possible only if the supremum is finite. -/
theorem source_harmonized_kernel (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0) :
    (BddAbove (range fun x => -Q x x) →
      let c := ⨆ x, -Q x x
      0 ≤ c ∧ (∀ x, -Q x x ≤ c) ∧
      (0 < c → (∀ x y, 0 ≤ sourceHarmonizedKernel Q c x y) ∧
        (∀ x, HasSum (sourceHarmonizedKernel Q c x) 1) ∧
        ∀ x y, Q x y = c * (sourceHarmonizedKernel Q c x y - if x = y then 1 else 0)) ∧
      (c = 0 → ∀ (P : E → E → ℝ) x y, Q x y = c * (P x y - if x = y then 1 else 0))) ∧
    (∀ (c : ℝ) (P : E → E → ℝ), 0 ≤ c → (∀ x y, 0 ≤ P x y) → (∀ x, HasSum (P x) 1) →
      (∀ x y, Q x y = c * (P x y - if x = y then 1 else 0)) →
      BddAbove (range fun x => -Q x x) ∧ ∀ x, -Q x x ≤ c) := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow
  refine ⟨fun hB => ?_, fun c P hc hP hPs hfac => ?_⟩
  · intro c
    have hle : ∀ x, -Q x x ≤ c := fun x => le_ciSup hB x
    have hc0 : 0 ≤ c := by
      rcases isEmpty_or_nonempty E with hE | hne
      · exact (Real.iSup_of_isEmpty (fun x => -Q x x)).symm ▸ le_rfl
      · obtain ⟨x0⟩ := hne
        exact le_trans (by linarith [hd x0] : (0:ℝ) ≤ -Q x0 x0) (hle x0)
    refine ⟨hc0, hle, fun hcpos => ⟨fun x y => ?_, fun x => ?_, fun x y => ?_⟩, fun hc P x y => ?_⟩
    · unfold sourceHarmonizedKernel
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]
        have : -Q x x / c ≤ 1 := (div_le_one hcpos).mpr (hle x)
        have : Q x x / c = -(-Q x x / c) := by ring
        linarith
      · simp only [hxy, ↓reduceIte, zero_add]; exact div_nonneg (hoff x y hxy) hcpos.le
    · have h := (hasSum_ite_eq x (1 : ℝ)).add ((hrow x).div_const c)
      simp only [zero_div, add_zero] at h
      convert h using 1
      funext y
      unfold sourceHarmonizedKernel
      by_cases hy : x = y
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    · unfold sourceHarmonizedKernel
      field_simp
      ring
    · have hx : ∀ x, Q x x = 0 := fun x => le_antisymm (hd x) (by linarith [hle x, hc])
      rw [sourceQ_conservative_row_zero Q hoff hrow x (hx x) y, hc, zero_mul]
  · have hb : ∀ x, -Q x x ≤ c := by
      intro x
      have hPle : P x x ≤ 1 := by
        have := (hPs x).summable.le_tsum x (fun j _ => hP x j)
        rwa [(hPs x).tsum_eq] at this
      rw [hfac x x]
      simp only [↓reduceIte]
      nlinarith [hP x x]
    exact ⟨⟨c, by rintro _ ⟨x, rfl⟩; exact hb x⟩, hb⟩

/-- Remark `choix-La-Q`, harmonized chain: the actual harmonized construction
(constant rate `c = sup_x −Q(x,x) > 0`, harmonized kernel) has the same path
law as any construction with generator `Q` and the same initial law. -/
theorem source_harmonized_path_law (Q : E → E → ℝ)
    (hoff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, HasSum (Q x) 0)
    (C : SourceCtmcOriginalConstruction Ω E) (D : SourceCtmcOriginalConstruction Ω' E)
    (hCQ : C.generator = Q) (c : ℝ) (hc : 0 < c) (hDr : ∀ x, D.rate x = c)
    (hDK : ∀ x y, D.chain.transition x y = ENNReal.ofReal (sourceHarmonizedKernel Q c x y))
    (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hcQ : ∀ x, -Q x x ≤ c) :
    D.generator = Q ∧ C.chain.measure.map C.path = D.chain.measure.map D.path := by
  have hd := sourceQ_conservative_diag_nonpos Q hoff hrow
  have hnn : ∀ x y, 0 ≤ sourceHarmonizedKernel Q c x y := by
    intro x y
    unfold sourceHarmonizedKernel
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have : -Q x x / c ≤ 1 := (div_le_one hc).mpr (hcQ x)
      have : Q x x / c = -(-Q x x / c) := by ring
      linarith
    · simp only [hxy, ↓reduceIte, zero_add]; exact div_nonneg (hoff x y hxy) hc.le
  have hgD : D.generator = Q := by
    funext x y
    unfold SourceCtmcOriginalConstruction.generator sourceCtmcGenerator
    rw [hDK, ENNReal.toReal_ofReal (hnn x y), hDr]
    unfold sourceHarmonizedKernel
    by_cases hy : y = x
    · subst hy; field_simp; ring
    · simp only [Ne.symm hy, ↓reduceIte, hy, zero_add, sub_zero]; field_simp
  exact ⟨hgD, source_carac_L_path_law_only_Q C D hν (hCQ.trans hgD.symm)⟩

end ProSto.Poisson
