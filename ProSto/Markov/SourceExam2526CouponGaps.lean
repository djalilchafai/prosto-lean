import ProSto.Markov.SourceExam2526CouponCollectorTail
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Coupon collector: independent geometric gaps and mean (exam 2025–2026, question 2(a))

Source: `examen-prosto-2025-2026.tex`, lines 241–253 (question 2(a)) and the solution,
lines 553–557.

`(Z_n)_{n ≥ 1}` i.i.d. uniform on `{1,…,d}` is represented by `Z : ℕ → Ω → Fin d`
(`Z k` stands for `Z_{k+1}`, as in `SourceExam2526CouponCollectorTail`).

A generic part treats a recursive sequence `S_{n+1} = f(S_n, W_n)` driven by i.i.d. uniform
`W_n` with a level function `ℓ` that, below a level `L`, moves up by `0` or `1`, the number of
values raising it from level `i` being `a i`: the successive first hitting times of levels
`1, …, m` have an explicit product joint law (`exam2526_levelEvent_prob`). For the coupon
collector, `S_n = {Z_1,…,Z_n}` and `ℓ = card`; the record times
`T_i = inf{n ≥ 1 : card{Z_1,…,Z_n} = i}` then have independent geometric gaps
(`source_exam2526_coupon_gaps`), `T` has the law of a sum of independent
`Geo_{ℕ*}((d-i+1)/d)` (`source_exam2526_coupon_law`), `E T = d ∑ 1/i`
(`source_exam2526_coupon_mean`) and `d ∑_{i ≤ d} 1/i = d log d + d γ + o(d)`
(`source_exam2526_harmonic_asymptotic`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ProSto.Markov

section levels

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {β : Type*}

/-- The prefix `(W_0, …, W_{N-1})` of a driver sequence. -/
def exam2526Pre (W : ℕ → Ω → Fin d) (N : ℕ) (ω : Ω) : Fin N → Fin d := fun j => W j ω

/-- A recursive sequence `S_0 = s₀`, `S_{n+1} = f(S_n, W_n)`. -/
def exam2526StateSeq (f : β → Fin d → β) (s0 : β) (W : ℕ → Ω → Fin d) : ℕ → Ω → β
  | 0 => fun _ => s0
  | n + 1 => fun ω => f (exam2526StateSeq f s0 W n ω) (W n ω)

/-- The same recursion on a finite prefix. -/
def exam2526StateOf (f : β → Fin d → β) (s0 : β) : (N : ℕ) → (Fin N → Fin d) → β
  | 0, _ => s0
  | N + 1, p => f (exam2526StateOf f s0 N (Fin.init p)) (p (Fin.last N))

variable (f : β → Fin d → β) (s0 : β) (W : ℕ → Ω → Fin d)

theorem exam2526_stateSeq_eq_stateOf (N : ℕ) (ω : Ω) :
    exam2526StateSeq f s0 W N ω = exam2526StateOf f s0 N (exam2526Pre W N ω) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change f (exam2526StateSeq f s0 W N ω) (W N ω) = _
    rw [ih]; rfl

theorem exam2526_pre_eq_of_le {N M : ℕ} (hMN : M ≤ N) {ω ω' : Ω}
    (h : exam2526Pre W N ω = exam2526Pre W N ω') : exam2526Pre W M ω = exam2526Pre W M ω' := by
  funext j
  exact congrFun h ⟨j, by omega⟩

theorem exam2526_stateSeq_dep {N : ℕ} {ω ω' : Ω} (h : exam2526Pre W N ω = exam2526Pre W N ω')
    (n : ℕ) (hn : n ≤ N) : exam2526StateSeq f s0 W n ω = exam2526StateSeq f s0 W n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (exam2526StateSeq f s0 W n ω) (W n ω) = f (exam2526StateSeq f s0 W n ω') (W n ω')
    rw [ih (by omega)]
    congr 1
    exact congrFun h ⟨n, by omega⟩

/-- An event determined by the prefix `(W_0,…,W_{N-1})`. -/
def Exam2526PreDetermined (N : ℕ) (A : Set Ω) : Prop :=
  ∀ ω ω', exam2526Pre W N ω = exam2526Pre W N ω' → (ω ∈ A ↔ ω' ∈ A)

theorem exam2526_preDetermined_mono {N M : ℕ} (hNM : N ≤ M) {A : Set Ω}
    (hA : Exam2526PreDetermined W N A) : Exam2526PreDetermined W M A :=
  fun ω ω' h => hA ω ω' (exam2526_pre_eq_of_le W hNM h)

theorem exam2526_preDetermined_eq {N : ℕ} {A : Set Ω} (hA : Exam2526PreDetermined W N A) :
    A = exam2526Pre W N ⁻¹' (exam2526Pre W N '' A) := by
  ext ω
  constructor
  · intro h; exact ⟨ω, h, rfl⟩
  · rintro ⟨ω', h', he⟩; exact (hA ω' ω he).mp h'

variable {W}

theorem exam2526_measurable_pre (hW : ∀ n, Measurable (W n)) (N : ℕ) :
    Measurable (exam2526Pre W N) :=
  measurable_pi_iff.mpr (fun j => hW j)

theorem exam2526_preDetermined_measurable (hW : ∀ n, Measurable (W n)) {N : ℕ} {A : Set Ω}
    (hA : Exam2526PreDetermined W N A) : MeasurableSet A := by
  rw [exam2526_preDetermined_eq W hA]
  exact exam2526_measurable_pre hW N (Set.toFinite _).measurableSet

variable (P : Measure Ω) [IsProbabilityMeasure P]

theorem exam2526_prob_mem_finset (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹)
    (hW : ∀ n, Measurable (W n)) (n : ℕ) (V : Finset (Fin d)) :
    P (W n ⁻¹' ↑V) = (V.card : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  rw [← sum_measure_preimage_singleton V (fun w _ => hW n (measurableSet_singleton w))]
  simp [hunif]

/-- `P(W_0 = p_0, …, W_{N-1} = p_{N-1}) = d^{-N}`. -/
theorem exam2526_atom (hind : iIndepFun W P)
    (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹) (N : ℕ) (p : Fin N → Fin d) :
    P (exam2526Pre W N ⁻¹' {p}) = ((d : ℝ≥0∞)⁻¹) ^ N := by
  classical
  let t : ℕ → Set (Fin d) := fun j => if h : j < N then {p ⟨j, h⟩} else Set.univ
  have hset : exam2526Pre W N ⁻¹' {p} = ⋂ j ∈ Finset.range N, W j ⁻¹' t j := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_range, t, exam2526Pre]
    constructor
    · rintro h1 j hj
      rw [dif_pos hj]; exact congrFun h1 ⟨j, hj⟩
    · intro h
      funext j
      have := h j.val j.isLt; rw [dif_pos j.isLt] at this; exact this
  rw [hset, hind.measure_inter_preimage_eq_mul (Finset.range N)
    (fun j _ => (Set.toFinite _).measurableSet)]
  rw [Finset.prod_congr rfl (g := fun _ => (d : ℝ≥0∞)⁻¹)]
  · simp
  · intro j hj
    simp only [t, dif_pos (Finset.mem_range.mp hj)]
    exact hunif j _

/-- `P(W_0 = p_0, …, W_{N-1} = p_{N-1}, W_N ∈ V) = d^{-N} |V|/d`. -/
theorem exam2526_atom_next (hW : ∀ n, Measurable (W n)) (hind : iIndepFun W P)
    (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹) (N : ℕ) (p : Fin N → Fin d)
    (V : Finset (Fin d)) :
    P (exam2526Pre W N ⁻¹' {p} ∩ W N ⁻¹' ↑V) =
      ((d : ℝ≥0∞)⁻¹) ^ N * ((V.card : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) := by
  classical
  let t : ℕ → Set (Fin d) := fun j => if h : j < N then {p ⟨j, h⟩} else ↑V
  have hset : exam2526Pre W N ⁻¹' {p} ∩ W N ⁻¹' ↑V = ⋂ j ∈ Finset.range (N + 1), W j ⁻¹' t j := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_range, t, exam2526Pre]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjN : j < N
      · rw [dif_pos hjN]; exact congrFun h1 ⟨j, hjN⟩
      · rw [dif_neg hjN]; rw [show j = N by omega]; exact h2
    · intro h
      refine ⟨funext (fun j => ?_), ?_⟩
      · have := h j.val (by omega); rw [dif_pos j.isLt] at this; exact this
      · have := h N (by omega); rw [dif_neg (lt_irrefl N)] at this; exact this
  rw [hset, hind.measure_inter_preimage_eq_mul (Finset.range (N + 1))
    (fun j _ => (Set.toFinite _).measurableSet), Finset.prod_range_succ]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => (d : ℝ≥0∞)⁻¹)]
    · simp
    · intro j hj
      simp only [t, dif_pos (Finset.mem_range.mp hj)]
      exact hunif j _
  · simp only [t, dif_neg (lt_irrefl N)]
    exact exam2526_prob_mem_finset P hunif hW N V

/-- One step with a prefix-dependent set of admissible values of constant cardinality. -/
theorem exam2526_past_next_dep (hW : ∀ n, Measurable (W n)) (hind : iIndepFun W P)
    (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹) (N : ℕ) (B : Set (Fin N → Fin d))
    (g : (Fin N → Fin d) → Finset (Fin d)) (c : ℕ) (hg : ∀ p ∈ B, (g p).card = c) :
    P (exam2526Pre W N ⁻¹' B ∩ {ω | W N ω ∈ g (exam2526Pre W N ω)}) =
      P (exam2526Pre W N ⁻¹' B) * ((c : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) := by
  classical
  have hU : exam2526Pre W N ⁻¹' B ∩ {ω | W N ω ∈ g (exam2526Pre W N ω)} =
      ⋃ p ∈ B.toFinset, (exam2526Pre W N ⁻¹' {p} ∩ W N ⁻¹' ↑(g p)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_toFinset, Set.mem_singleton_iff, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2⟩
    · rintro ⟨p, hp, rfl, h2⟩; exact ⟨hp, h2⟩
  have hB : exam2526Pre W N ⁻¹' B = ⋃ p ∈ B.toFinset, exam2526Pre W N ⁻¹' {p} := by
    ext ω; simp
  have hmeas : ∀ p : Fin N → Fin d, MeasurableSet (exam2526Pre W N ⁻¹' {p}) :=
    fun p => exam2526_measurable_pre hW N (measurableSet_singleton p)
  rw [hU, measure_biUnion_finset, hB, measure_biUnion_finset, Finset.sum_mul]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [exam2526_atom_next P hW hind hunif, hg p (Set.mem_toFinset.mp hp), exam2526_atom P hind hunif]
  · intro p _ q _ hpq
    exact Set.disjoint_left.mpr (fun ω h1 h2 => hpq (h1.symm.trans h2))
  · exact fun p _ => hmeas p
  · intro p _ q _ hpq
    exact Set.disjoint_left.mpr (fun ω h1 h2 => hpq (h1.1.symm.trans h2.1))
  · exact fun p _ => (hmeas p).inter (hW N (Set.toFinite _).measurableSet)

end levels

section levelcross

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {β : Type*}
variable (f : β → Fin d → β) (s0 : β) (W : ℕ → Ω → Fin d) (ℓ : β → ℕ)

/-- Hitting time `inf{n ∈ ℕ : ℓ(S_n) = i}` of level `i` (`inf ∅ = ∞`). -/
def exam2526LevelHit (i : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ℓ (exam2526StateSeq f s0 W n ω) = i), (n : ℕ∞)

theorem exam2526_levelHit_eq_iff (i N : ℕ) (ω : Ω) :
    exam2526LevelHit f s0 W ℓ i ω = N ↔
      ℓ (exam2526StateSeq f s0 W N ω) = i ∧ ∀ n < N, ℓ (exam2526StateSeq f s0 W n ω) ≠ i := by
  classical
  have key : ∀ M, ℓ (exam2526StateSeq f s0 W M ω) = i →
      (∀ n < M, ℓ (exam2526StateSeq f s0 W n ω) ≠ i) → exam2526LevelHit f s0 W ℓ i ω = M := by
    intro M hM hmin
    refine le_antisymm (iInf₂_le M hM) (le_iInf₂ (fun n hn => ?_))
    by_contra hlt
    have : n < M := by exact_mod_cast (lt_of_not_ge hlt)
    exact hmin n this hn
  constructor
  · intro hN
    by_cases h : ∃ n, ℓ (exam2526StateSeq f s0 W n ω) = i
    · have h0 := key (Nat.find h) (Nat.find_spec h) (fun n hn => Nat.find_min h hn)
      have hNe : Nat.find h = N := by exact_mod_cast h0.symm.trans hN
      rw [← hNe]
      exact ⟨Nat.find_spec h, fun n hn => Nat.find_min h hn⟩
    · push Not at h
      have : exam2526LevelHit f s0 W ℓ i ω = ⊤ := by
        simp [exam2526LevelHit, h]
      rw [this] at hN
      exact absurd hN (ENat.top_ne_coe N)
  · rintro ⟨h1, h2⟩; exact key N h1 h2

/-- Level dynamics: below level `L`, one step raises the level by `0` or `1`, and the
number of driver values raising it from level `i` is `a i`. -/
structure Exam2526LevelStep (L : ℕ) (a : ℕ → ℕ) : Prop where
  step : ∀ s, ℓ s < L → ∀ w, ℓ (f s w) = ℓ s ∨ ℓ (f s w) = ℓ s + 1
  card : ∀ s, ℓ s < L → (Finset.univ.filter (fun w => ℓ (f s w) = ℓ s + 1)).card = a (ℓ s)

variable {f s0 W ℓ} {L : ℕ} {a : ℕ → ℕ}

theorem exam2526_level_lt_of_ne (hL : Exam2526LevelStep f ℓ L a) (h0 : ℓ s0 = 0) (ω : Ω)
    {j N : ℕ} (hj : j ≤ L) (hne : ∀ n < N, ℓ (exam2526StateSeq f s0 W n ω) ≠ j) :
    ∀ n < N, ℓ (exam2526StateSeq f s0 W n ω) < j := by
  intro n hn
  induction n with
  | zero =>
    have := hne 0 hn
    change ℓ s0 < j
    change ℓ s0 ≠ j at this
    omega
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hne (n + 1) hn
    have e : exam2526StateSeq f s0 W (n + 1) ω = f (exam2526StateSeq f s0 W n ω) (W n ω) := rfl
    rw [e] at h2 ⊢
    rcases hL.step (exam2526StateSeq f s0 W n ω) (by omega) (W n ω) with h | h <;> omega

theorem exam2526_level_mono (hL : Exam2526LevelStep f ℓ L a) (ω : Ω) (b : ℕ) :
    ∀ t, (∀ n, b ≤ n → n < b + t → ℓ (exam2526StateSeq f s0 W n ω) < L) →
      ℓ (exam2526StateSeq f s0 W b ω) ≤ ℓ (exam2526StateSeq f s0 W (b + t) ω) := by
  intro t
  induction t with
  | zero => intro _; exact le_rfl
  | succ t ih =>
    intro h
    have h1 := ih (fun n h1 h2 => h n h1 (by omega))
    have h2 := h (b + t) (by omega) (by omega)
    have e : exam2526StateSeq f s0 W (b + (t + 1)) ω =
      f (exam2526StateSeq f s0 W (b + t) ω) (W (b + t) ω) := rfl
    rw [e]
    rcases hL.step _ h2 (W (b + t) ω) with h | h <;> omega

/-- Partial sums `k_0 + ⋯ + k_{i-1}`. -/
def exam2526Cum (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, k l

theorem exam2526_cum_mono (k : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : exam2526Cum k i ≤ exam2526Cum k j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem exam2526_cum_succ (k : ℕ → ℕ) (i : ℕ) : exam2526Cum k (i + 1) = exam2526Cum k i + k i :=
  Finset.sum_range_succ _ _

theorem exam2526_cum_lt (k : ℕ → ℕ) {i j : ℕ} (hij : i < j) (hk : ∀ l < j, 1 ≤ k l) :
    exam2526Cum k i < exam2526Cum k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [exam2526_cum_succ]
    have := hk j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · have := ih h (fun l hl => hk l (by omega)); omega
    · subst h; omega

variable (f s0 W ℓ)

/-- The event `{T_{i+1} = k_0 + ⋯ + k_i for all i < m}` (levels `1, …, m` are first reached at
the prescribed times). -/
def exam2526LevelEvent (k : ℕ → ℕ) (m : ℕ) : Set Ω :=
  {ω | ∀ i < m, exam2526LevelHit f s0 W ℓ (i + 1) ω = (exam2526Cum k (i + 1) : ℕ∞)}

variable {f s0 W ℓ}

theorem exam2526_levelEvent_level (h0 : ℓ s0 = 0) (k : ℕ → ℕ) (m : ℕ) {ω : Ω}
    (hω : ω ∈ exam2526LevelEvent f s0 W ℓ k m) :
    ℓ (exam2526StateSeq f s0 W (exam2526Cum k m) ω) = m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact h0
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ((exam2526_levelHit_eq_iff f s0 W ℓ _ _ ω).mp (hω m' (by omega))).1

theorem exam2526_levelEvent_det (k : ℕ → ℕ) (m : ℕ) :
    Exam2526PreDetermined W (exam2526Cum k m) (exam2526LevelEvent f s0 W ℓ k m) := by
  intro ω ω' h
  simp only [exam2526LevelEvent, Set.mem_setOf_eq]
  refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
  rw [exam2526_levelHit_eq_iff, exam2526_levelHit_eq_iff]
  have hle : exam2526Cum k (i + 1) ≤ exam2526Cum k m := exam2526_cum_mono k (by omega)
  rw [exam2526_stateSeq_dep f s0 W h _ hle]
  refine and_congr Iff.rfl (forall_congr' (fun n => forall_congr' (fun hn => ?_)))
  rw [exam2526_stateSeq_dep f s0 W h n (by omega)]

theorem exam2526_levelEvent_succ (hL : Exam2526LevelStep f ℓ L a) (h0 : ℓ s0 = 0) (k : ℕ → ℕ)
    (m : ℕ) (hmL : m + 1 ≤ L) (hk : ∀ l < m + 1, 1 ≤ k l) (ω : Ω) :
    ω ∈ exam2526LevelEvent f s0 W ℓ k (m + 1) ↔
      ω ∈ exam2526LevelEvent f s0 W ℓ k m ∧
        (∀ t, 1 ≤ t → t < k m → ℓ (exam2526StateSeq f s0 W (exam2526Cum k m + t) ω) = m) ∧
        ℓ (exam2526StateSeq f s0 W (exam2526Cum k m + k m) ω) = m + 1 := by
  simp only [exam2526LevelEvent, Set.mem_setOf_eq]
  constructor
  · intro h
    have hm : ω ∈ exam2526LevelEvent f s0 W ℓ k m := fun i hi => h i (by omega)
    have hlev := exam2526_levelEvent_level h0 k m hm
    have hT := (exam2526_levelHit_eq_iff f s0 W ℓ _ _ ω).mp (h m (by omega))
    rw [exam2526_cum_succ] at hT
    refine ⟨fun i hi => h i (by omega), fun t ht1 ht2 => ?_, hT.1⟩
    have hlt := exam2526_level_lt_of_ne hL h0 ω hmL hT.2
    have hup := hlt (exam2526Cum k m + t) (by omega)
    have hmono := exam2526_level_mono (s0 := s0) (W := W) hL ω (exam2526Cum k m) t (fun n h1 h2 => by
      have := hlt n (by omega); omega)
    omega
  · rintro ⟨hm, hwin, hjump⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact hm i hi
    · rw [hi]
      rw [exam2526_levelHit_eq_iff, exam2526_cum_succ]
      refine ⟨hjump, fun n hn => ?_⟩
      have hlev := exam2526_levelEvent_level h0 k m hm
      by_cases hn1 : exam2526Cum k m ≤ n
      · obtain ⟨t, rfl⟩ : ∃ t, n = exam2526Cum k m + t := ⟨n - exam2526Cum k m, by omega⟩
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht; rw [add_zero, hlev]; omega
        · rw [hwin t ht (by omega)]; omega
      · rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0; simp [exam2526Cum] at hn1
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hT := (exam2526_levelHit_eq_iff f s0 W ℓ _ _ ω).mp (hm m' (by omega))
          have := exam2526_level_lt_of_ne hL h0 ω (by omega) hT.2 n (by omega)
          omega

end levelcross

section levelprob

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {β : Type*}
variable {f : β → Fin d → β} {s0 : β} {W : ℕ → Ω → Fin d} {ℓ : β → ℕ} {L : ℕ} {a : ℕ → ℕ}
variable (P : Measure Ω) [IsProbabilityMeasure P]

theorem exam2526_level_card_stay (hL : Exam2526LevelStep f ℓ L a) (s : β) (hs : ℓ s < L) :
    (Finset.univ.filter (fun w => ℓ (f s w) = ℓ s)).card = d - a (ℓ s) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun w => ℓ (f s w) = ℓ s + 1)
  rw [hL.card s hs, Finset.card_univ, Fintype.card_fin] at h
  have he : Finset.univ.filter (fun w => ℓ (f s w) = ℓ s) =
      Finset.univ.filter (fun w => ¬ ℓ (f s w) = ℓ s + 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hL.step s hs w with h | h <;> omega
  rw [he]; omega

/-- One step of the level process from a prefix-determined event at a fixed level `v < L`:
the level stays with probability `(d - a v)/d` and goes up with probability `a v / d`. -/
theorem exam2526_level_one_step (hL : Exam2526LevelStep f ℓ L a) (hW : ∀ n, Measurable (W n))
    (hind : iIndepFun W P) (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹)
    (N : ℕ) (A : Set Ω) (hA : Exam2526PreDetermined W N A) (v : ℕ) (hv : v < L)
    (hlev : ∀ ω ∈ A, ℓ (exam2526StateSeq f s0 W N ω) = v) :
    P (A ∩ {ω | ℓ (exam2526StateSeq f s0 W (N + 1) ω) = v + 1}) =
        P A * ((a v : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) ∧
      P (A ∩ {ω | ℓ (exam2526StateSeq f s0 W (N + 1) ω) = v}) =
        P A * (((d - a v : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) := by
  classical
  set B := exam2526Pre W N '' A
  have hAB : A = exam2526Pre W N ⁻¹' B := exam2526_preDetermined_eq W hA
  have hBlev : ∀ p ∈ B, ℓ (exam2526StateOf f s0 N p) = v := by
    rintro p ⟨ω, hω, rfl⟩
    rw [← exam2526_stateSeq_eq_stateOf]; exact hlev ω hω
  have hev : ∀ target : ℕ, A ∩ {ω | ℓ (exam2526StateSeq f s0 W (N + 1) ω) = target} =
      exam2526Pre W N ⁻¹' B ∩ {ω | W N ω ∈ (fun p => Finset.univ.filter
        (fun w => ℓ (f (exam2526StateOf f s0 N p) w) = target)) (exam2526Pre W N ω)} := by
    intro target
    rw [← hAB]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    have e : exam2526StateSeq f s0 W (N + 1) ω = f (exam2526StateSeq f s0 W N ω) (W N ω) := rfl
    rw [e, exam2526_stateSeq_eq_stateOf]
  constructor
  · rw [hev]
    refine (exam2526_past_next_dep P hW hind hunif N B (fun p => Finset.univ.filter
      (fun w => ℓ (f (exam2526StateOf f s0 N p) w) = v + 1)) (a v) ?_).trans (by rw [← hAB])
    intro p hp
    have := hL.card (exam2526StateOf f s0 N p) (by rw [hBlev p hp]; exact hv)
    rw [hBlev p hp] at this; exact this
  · rw [hev]
    refine (exam2526_past_next_dep P hW hind hunif N B (fun p => Finset.univ.filter
      (fun w => ℓ (f (exam2526StateOf f s0 N p) w) = v)) (d - a v) ?_).trans (by rw [← hAB])
    intro p hp
    have := exam2526_level_card_stay hL (exam2526StateOf f s0 N p) (by rw [hBlev p hp]; exact hv)
    rw [hBlev p hp] at this; exact this

/-- Joint law of the successive level-hitting times: for `m ≤ L` and gaps `k_i ≥ 1`,
`P(T_{i+1} = k_0 + ⋯ + k_i, i < m) = ∏_{i<m} ((d - a i)/d)^{k_i - 1} (a i / d)`. -/
theorem exam2526_levelEvent_prob (hL : Exam2526LevelStep f ℓ L a) (hW : ∀ n, Measurable (W n))
    (hind : iIndepFun W P) (hunif : ∀ n w, P (W n ⁻¹' {w}) = (d : ℝ≥0∞)⁻¹) (h0 : ℓ s0 = 0)
    (k : ℕ → ℕ) (m : ℕ) (hmL : m ≤ L) (hk : ∀ i < m, 1 ≤ k i) :
    P (exam2526LevelEvent f s0 W ℓ k m) = ∏ i ∈ Finset.range m,
      (((d - a i : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) ^ (k i - 1) * ((a i : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) := by
  induction m with
  | zero =>
    have : exam2526LevelEvent f s0 W ℓ k 0 = Set.univ := by
      ext ω; simp [exam2526LevelEvent]
    rw [this, measure_univ]; simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih (by omega) (fun i hi => hk i (by omega)), ← mul_assoc]
    set E := exam2526LevelEvent f s0 W ℓ k m
    set c := exam2526Cum k m
    -- window events
    let A : ℕ → Set Ω := fun j =>
      E ∩ {ω | ∀ t, 1 ≤ t → t ≤ j → ℓ (exam2526StateSeq f s0 W (c + t) ω) = m}
    have hAdet : ∀ j, Exam2526PreDetermined W (c + j) (A j) := by
      intro j ω ω' h
      simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq]
      refine and_congr (exam2526_preDetermined_mono W (by omega)
        (exam2526_levelEvent_det k m) ω ω' h) ?_
      refine forall_congr' (fun t => forall_congr' (fun _ => forall_congr' (fun ht => ?_)))
      rw [exam2526_stateSeq_dep f s0 W h _ (by omega)]
    have hAlev : ∀ j, ∀ ω ∈ A j, ℓ (exam2526StateSeq f s0 W (c + j) ω) = m := by
      intro j ω hω
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; exact exam2526_levelEvent_level h0 k m hω.1
      · exact hω.2 j hj le_rfl
    have hAsucc : ∀ j, A (j + 1) = A j ∩ {ω | ℓ (exam2526StateSeq f s0 W (c + j + 1) ω) = m} := by
      intro j
      ext ω
      simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun t ht1 ht2 => h2 t ht1 (by omega)⟩, h2 (j + 1) (by omega) le_rfl⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun t ht1 ht2 => ?_⟩
        rcases Nat.lt_or_ge t (j + 1) with h | h
        · exact h2 t ht1 (by omega)
        · rw [show t = j + 1 by omega, ← add_assoc]; exact h3
    have hAprob : ∀ j, P (A j) = P E * (((d - a m : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) ^ j := by
      intro j
      induction j with
      | zero =>
        have : A 0 = E := by
          ext ω; simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun h => h.1, fun h => ⟨h, fun t h1 h2 => by omega⟩⟩
        rw [this, pow_zero, mul_one]
      | succ j ihj =>
        rw [hAsucc, (exam2526_level_one_step P hL hW hind hunif (c + j) (A j) (hAdet j) m
          (by omega) (hAlev j)).2, ihj, pow_succ, mul_assoc]
    have hfinal : exam2526LevelEvent f s0 W ℓ k (m + 1) =
        A (k m - 1) ∩ {ω | ℓ (exam2526StateSeq f s0 W (c + (k m - 1) + 1) ω) = m + 1} := by
      have hkm := hk m (by omega)
      ext ω
      rw [exam2526_levelEvent_succ hL h0 k m (by omega) hk ω]
      simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [show c + (k m - 1) + 1 = c + k m by omega]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun t ht1 ht2 => h2 t ht1 (by omega)⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun t ht1 ht2 => h2 t ht1 (by omega), h3⟩
    rw [hfinal, (exam2526_level_one_step P hL hW hind hunif (c + (k m - 1)) (A (k m - 1))
      (hAdet _) m (by omega) (hAlev _)).1, hAprob]

end levelprob

section abstractlaw

/-- `∑_{k : Fin m → ℕ} ∏_i g_i(k_i) = ∏_i ∑_n g_i(n)`. -/
theorem exam2526_tsum_prod_pi : ∀ (m : ℕ) (g : Fin m → ℕ → ℝ≥0∞),
    ∑' k : Fin m → ℕ, ∏ i, g i (k i) = ∏ i, ∑' n, g i n
  | 0, g => by simp
  | m + 1, g => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, exam2526_tsum_prod_pi m]
    rw [ENNReal.tsum_mul_right]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
  (G : Fin m → Ω → ℕ∞) (g : Fin m → ℕ → ℝ≥0∞)

/-- The event `{G_i = k_i for all i}`. -/
def exam2526JointEvent (k : Fin m → ℕ) : Set Ω := {ω | ∀ i, G i ω = (k i : ℕ∞)}

/-- A family of `ℕ∞`-valued variables whose joint law on positive integer tuples is the
product of the probability mass functions `g_i` on `ℕ*`. -/
structure Exam2526PosJointLaw : Prop where
  meas : ∀ i, Measurable (G i)
  mass : ∀ i, ∑' n, g i n = 1
  zero : ∀ i, g i 0 = 0
  joint : ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → P (exam2526JointEvent G k) = ∏ i, g i (k i)

variable {P G g}

theorem exam2526_jointEvent_measurable (hG : ∀ i, Measurable (G i)) (k : Fin m → ℕ) :
    MeasurableSet (exam2526JointEvent G k) := by
  have : exam2526JointEvent G k = ⋂ i, G i ⁻¹' {(k i : ℕ∞)} := by
    ext ω; simp [exam2526JointEvent]
  rw [this]; exact MeasurableSet.iInter (fun i => hG i (measurableSet_singleton _))

theorem exam2526_jointEvent_disjoint : Pairwise (Function.onFun Disjoint
    (exam2526JointEvent (Ω := Ω) G)) := by
  intro k k' hkk'
  refine Set.disjoint_left.mpr (fun ω h1 h2 => hkk' (funext (fun i => ?_)))
  have := (h1 i).symm.trans (h2 i)
  exact_mod_cast this

theorem Exam2526PosJointLaw.all (h : Exam2526PosJointLaw P G g) (k : Fin m → ℕ) :
    P (exam2526JointEvent G k) = ∏ i, g i (k i) := by
  classical
  set F : (Fin m → ℕ) → ℝ≥0∞ := fun k => P (exam2526JointEvent G k)
  set Q : (Fin m → ℕ) → ℝ≥0∞ := fun k => ∏ i, g i (k i)
  have hQF : ∀ k, Q k ≤ F k := by
    intro k
    by_cases hk : ∀ i, 1 ≤ k i
    · exact (h.joint k hk).ge
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      have : Q k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [show k i = 0 by omega]; exact h.zero i)
      rw [this]; exact bot_le
  have hsumF : ∑' k, F k ≤ 1 := by
    rw [← measure_iUnion exam2526_jointEvent_disjoint
      (fun k => exam2526_jointEvent_measurable h.meas k)]
    exact prob_le_one
  have hsumQ : ∑' k, Q k = 1 := by
    simp only [Q]; rw [exam2526_tsum_prod_pi]; simp [h.mass]
  have key : F k ≤ Q k := by
    by_contra hlt
    have := ENNReal.tsum_lt_tsum (hsumQ ▸ ENNReal.one_ne_top) hQF (lt_of_not_ge hlt)
    rw [hsumQ] at this
    exact absurd (this.trans_le hsumF) (lt_irrefl _)
  exact le_antisymm key (hQF k)

theorem Exam2526PosJointLaw.union (h : Exam2526PosJointLaw P G g) :
    P (⋃ k, exam2526JointEvent G k) = 1 := by
  rw [measure_iUnion exam2526_jointEvent_disjoint
    (fun k => exam2526_jointEvent_measurable h.meas k)]
  simp_rw [h.all]
  rw [exam2526_tsum_prod_pi]; simp [h.mass]

theorem Exam2526PosJointLaw.compl_null (h : Exam2526PosJointLaw P G g) :
    P (⋃ k, exam2526JointEvent G k)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub (MeasurableSet.iUnion (fun k =>
    exam2526_jointEvent_measurable h.meas k)), h.union, tsub_self]

theorem Exam2526PosJointLaw.top_null (h : Exam2526PosJointLaw P G g) (i : Fin m) :
    P {ω | G i ω = ⊤} = 0 := by
  refine measure_mono_null (fun ω hω => ?_) h.compl_null
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro k hk
  have := hk i
  rw [Set.mem_setOf_eq.mp hω] at this
  exact ENat.top_ne_coe _ this

theorem Exam2526PosJointLaw.decomp (h : Exam2526PosJointLaw P G g) (S : Set Ω)
    (hS : MeasurableSet S) : P S = ∑' k, P (S ∩ exam2526JointEvent G k) := by
  rw [← measure_inter_conull h.compl_null, Set.inter_iUnion, measure_iUnion]
  · intro k k' hkk'
    exact (exam2526_jointEvent_disjoint hkk').mono Set.inter_subset_right Set.inter_subset_right
  · exact fun k => hS.inter (exam2526_jointEvent_measurable h.meas k)

theorem Exam2526PosJointLaw.marginal (h : Exam2526PosJointLaw P G g) (i : Fin m) (n : ℕ) :
    P {ω | G i ω = n} = g i n := by
  classical
  rw [h.decomp {ω | G i ω = n} (h.meas i (measurableSet_singleton _))]
  let g' : Fin m → ℕ → ℝ≥0∞ := fun j a => if j = i then (if a = n then g i a else 0) else g j a
  have hterm : ∀ k, P ({ω | G i ω = n} ∩ exam2526JointEvent G k) = ∏ j, g' j (k j) := by
    intro k
    by_cases hk : k i = n
    · have : {ω | G i ω = n} ∩ exam2526JointEvent G k = exam2526JointEvent G k := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, exam2526JointEvent]
        exact ⟨fun h => h.2, fun h' => ⟨by rw [h' i, hk], h'⟩⟩
      rw [this, h.all]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp [g', hk]
      · simp [g', hj]
    · have : {ω | G i ω = n} ∩ exam2526JointEvent G k = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, exam2526JointEvent,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have := h1.symm.trans (h2 i)
        exact hk (by exact_mod_cast this.symm)
      rw [this, measure_empty]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g', hk])
  simp_rw [hterm]
  rw [exam2526_tsum_prod_pi]
  have : ∀ j, ∑' a, g' j a = if j = i then g i n else 1 := by
    intro j
    by_cases hj : j = i
    · simp only [g', hj, if_true]; rw [tsum_ite_eq]
    · simp only [g', hj, if_false]; exact h.mass j
  simp_rw [this]
  rw [Finset.prod_ite_eq']; simp

/-- The variables are independent (with laws `g_i`). -/
theorem Exam2526PosJointLaw.iIndep (h : Exam2526PosJointLaw P G g) : iIndepFun G P := by
  classical
  have hV : Measurable (fun ω i => G i ω) := measurable_pi_iff.mpr h.meas
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (h.meas i).aemeasurable)]
  refine Measure.ext_of_singleton (fun x => ?_)
  rw [Measure.map_apply hV (measurableSet_singleton _), ← Set.univ_pi_singleton,
    Measure.pi_pi]
  simp_rw [Measure.map_apply (h.meas _) (measurableSet_singleton _)]
  by_cases hx : ∃ i, x i = ⊤
  · obtain ⟨i, hi⟩ := hx
    have h0 : P (G i ⁻¹' {x i}) = 0 := by rw [hi]; exact h.top_null i
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
    refine measure_mono_null (fun ω hω => ?_) h0
    have := Set.mem_univ_pi.mp hω i
    exact this
  · push Not at hx
    set k : Fin m → ℕ := fun i => (x i).toNat
    have hxk : ∀ i, x i = (k i : ℕ∞) := fun i => (ENat.coe_toNat (hx i)).symm
    have hset : (fun ω i => G i ω) ⁻¹' Set.univ.pi (fun i => {x i}) = exam2526JointEvent G k := by
      ext ω; simp [exam2526JointEvent, hxk]
    rw [hset, h.all]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hxk i]
    exact (h.marginal i (k i)).symm

/-- Law of the sum: `P(∑ G_i = N) = ∑_{k : ∑ k = N} ∏ g_i(k_i)`. -/
theorem Exam2526PosJointLaw.sum_law (h : Exam2526PosJointLaw P G g) (N : ℕ) :
    P {ω | ∑ i, G i ω = (N : ℕ∞)} =
      ∑' k : Fin m → ℕ, if ∑ i, k i = N then ∏ i, g i (k i) else 0 := by
  classical
  have hV : Measurable (fun ω i => G i ω) := measurable_pi_iff.mpr h.meas
  have hS : MeasurableSet {ω | ∑ i, G i ω = (N : ℕ∞)} :=
    ((measurable_of_countable (fun x : Fin m → ℕ∞ => ∑ i, x i)).comp hV) (measurableSet_singleton _)
  rw [h.decomp _ hS]
  refine tsum_congr (fun k => ?_)
  have hsum : ∀ ω ∈ exam2526JointEvent G k, ∑ i, G i ω = ((∑ i, k i : ℕ) : ℕ∞) := by
    intro ω hω
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl (fun i _ => hω i)
  split_ifs with hk
  · rw [← h.all]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h' => h'.2, fun h' => ⟨by rw [hsum ω h', hk], h'⟩⟩
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    exfalso
    have := hω.1
    simp only [Set.mem_setOf_eq] at this
    rw [hsum ω hω.2] at this
    exact hk (by exact_mod_cast this)

end abstractlaw

section geometric

/-- The law `Geo_{ℕ*}(p)`: `P(G = k) = (1-p)^{k-1} p` for `k ≥ 1`, `P(G = 0) = 0`. -/
def exam2526Geo (p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := if k = 0 then 0 else (1 - p) ^ (k - 1) * p

theorem exam2526_geo_zero (p : ℝ≥0∞) : exam2526Geo p 0 = 0 := by simp [exam2526Geo]

theorem exam2526_geo_succ (p : ℝ≥0∞) (k : ℕ) : exam2526Geo p (k + 1) = (1 - p) ^ k * p := by
  simp [exam2526Geo]

theorem exam2526_geo_mass {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    ∑' k, exam2526Geo p k = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable, exam2526_geo_zero, zero_add]
  simp_rw [exam2526_geo_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1]
  exact ENNReal.inv_mul_cancel hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)

/-- `Geo_{ℕ*}(1)` is the Dirac mass at `1`. -/
theorem exam2526_geo_one (k : ℕ) : exam2526Geo 1 k = if k = 1 then 1 else 0 := by
  rcases k with _ | k
  · simp [exam2526Geo]
  · rcases k with _ | k <;> simp [exam2526Geo]

/-- The mean of `Geo_{ℕ*}(p)` is `1/p`. -/
theorem exam2526_geo_mean {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * exam2526Geo p k = p⁻¹ := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  set r : ℝ := (1 - p).toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hp1R : p.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hp1; simpa using this
  have hrp : r = 1 - p.toReal := by
    rw [hr, ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_one]
  have hr1 : r < 1 := by rw [hrp]; linarith
  have hterm : ∀ k : ℕ, (k : ℝ≥0∞) * exam2526Geo p k =
      ENNReal.ofReal ((k : ℝ) * (if k = 0 then 0 else r ^ (k - 1) * p.toReal)) := by
    intro k
    rcases k with _ | k
    · simp [exam2526Geo]
    · simp only [exam2526Geo, Nat.add_one_ne_zero, if_false, add_tsub_cancel_right]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow hr0, ENNReal.ofReal_natCast, hr, ENNReal.ofReal_toReal
          (ENNReal.sub_ne_top ENNReal.one_ne_top), ENNReal.ofReal_toReal hpt]
  have hsumm : Summable (fun k : ℕ => (k : ℝ) * (if k = 0 then 0 else r ^ (k - 1) * p.toReal)) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_one_ne_zero, if_false, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
        |>.congr (fun k => by simp)
    have h2 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
    exact ((h1.add h2).mul_right p.toReal).congr (fun k => by ring)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, hsumm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_one_ne_zero, if_false,
    add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have e1 := tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have e2 := tsum_geometric_of_lt_one hr0 hr1
  have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm |>.congr (fun k => by simp)
  have h2 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have : ∑' k : ℕ, ((k : ℝ) + 1) * (r ^ k * p.toReal) =
      (∑' k : ℕ, (k : ℝ) * r ^ k + ∑' k : ℕ, r ^ k) * p.toReal := by
    rw [← h1.tsum_add h2, ← tsum_mul_right]; congr 1; funext k; ring
  rw [this, e1, e2, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0), ENNReal.toReal_inv]
  congr 1
  have h1r : 1 - r = p.toReal := by rw [hrp]; ring
  rw [h1r]
  field_simp
  rw [hrp]; ring

/-- For `a ≤ d`, `1 - a/d = (d - a)/d`. -/
theorem exam2526_one_sub_div {d a : ℕ} (hd : 1 ≤ d) (had : a ≤ d) :
    1 - (a : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ = ((d - a : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [ENNReal.natCast_sub, ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hd0),
    ENNReal.mul_inv_cancel hd0 (ENNReal.natCast_ne_top d)]

end geometric

section hitmeas

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {β : Type*}
variable {f : β → Fin d → β} {s0 : β} {W : ℕ → Ω → Fin d} {ℓ : β → ℕ}

theorem exam2526_levelHit_eq_det (i N : ℕ) :
    Exam2526PreDetermined W N {ω | exam2526LevelHit f s0 W ℓ i ω = N} := by
  intro ω ω' h
  simp only [Set.mem_setOf_eq, exam2526_levelHit_eq_iff]
  rw [exam2526_stateSeq_dep f s0 W h N le_rfl]
  refine and_congr Iff.rfl (forall_congr' (fun n => forall_congr' (fun hn => ?_)))
  rw [exam2526_stateSeq_dep f s0 W h n hn.le]

theorem exam2526_levelHit_measurable (hW : ∀ n, Measurable (W n)) (i : ℕ) :
    Measurable (exam2526LevelHit f s0 W ℓ i) := by
  have hfin : ∀ N : ℕ, MeasurableSet {ω | exam2526LevelHit f s0 W ℓ i ω = N} :=
    fun N => exam2526_preDetermined_measurable hW (exam2526_levelHit_eq_det i N)
  refine measurable_to_countable' (fun v => ?_)
  induction v using ENat.recTopCoe with
  | top =>
    have : exam2526LevelHit f s0 W ℓ i ⁻¹' {⊤} =
        (⋃ N : ℕ, {ω | exam2526LevelHit f s0 W ℓ i ω = N})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, not_exists]
      constructor
      · intro h N hN; rw [h] at hN; exact ENat.top_ne_coe N hN
      · intro h
        induction hv : exam2526LevelHit f s0 W ℓ i ω using ENat.recTopCoe with
        | top => rfl
        | coe N => exact absurd hv (h N)
    rw [this]; exact (MeasurableSet.iUnion hfin).compl
  | coe N => exact hfin N

end hitmeas

/-- Gaps of a sequence of times: `G_0 = τ_1`, `G_i = τ_{i+1} - τ_i`. -/
def exam2526Gaps (τ : ℕ → ℕ∞) (i : ℕ) : ℕ∞ := if i = 0 then τ 1 else τ (i + 1) - τ i

theorem exam2526_gaps_iff (τ : ℕ → ℕ∞) (k : ℕ → ℕ) (m : ℕ) (hk : ∀ i < m, 1 ≤ k i) :
    (∀ i < m, exam2526Gaps τ i = k i) ↔ ∀ i < m, τ (i + 1) = (exam2526Cum k (i + 1) : ℕ∞) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i hi => hk i (by omega))
    constructor
    · intro h
      have hprev := ih'.mp (fun i hi => h i (by omega))
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hprev i hi
      · rw [hi]
        have hm := h m (by omega)
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simpa [exam2526Gaps, exam2526Cum] using hm
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hτ := hprev m' (by omega)
          simp only [exam2526Gaps, Nat.add_one_ne_zero, if_false] at hm
          rw [hτ] at hm
          rw [exam2526_cum_succ (k := k) (m' + 1)]
          have hk1 := hk (m' + 1) (by omega)
          induction hv : τ (m' + 1 + 1) using ENat.recTopCoe with
          | top => rw [hv] at hm; simp at hm
          | coe x =>
            rw [hv] at hm
            have : x - exam2526Cum k (m' + 1) = k (m' + 1) := by exact_mod_cast hm
            exact_mod_cast (by omega : x = exam2526Cum k (m' + 1) + k (m' + 1))
    · intro h
      have hprev := ih'.mpr (fun i hi => h i (by omega))
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hprev i hi
      · rw [hi]
        have hm := h m (by omega)
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simpa [exam2526Gaps, exam2526Cum] using hm
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hτ := h m' (by omega)
          simp only [exam2526Gaps, Nat.add_one_ne_zero, if_false]
          rw [hτ, hm, exam2526_cum_succ (k := k) (m' + 1)]
          have : exam2526Cum k (m' + 1) + k (m' + 1) - exam2526Cum k (m' + 1) = k (m' + 1) := by omega
          exact_mod_cast this

section coupon

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The set of values seen `{Z_1, …, Z_n}` (here `{Z 0, …, Z (n-1)}`). -/
def exam2526CouponSeen (Z : ℕ → Ω → Fin d) (n : ℕ) (ω : Ω) : Finset (Fin d) :=
  (Finset.range n).image (fun j => Z j ω)

/-- Solution lines 553–554: `T_i = inf{n ≥ 1 : card{Z_1,…,Z_n} = i}`. -/
def exam2526CouponRecord (Z : ℕ → Ω → Fin d) (i : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ (exam2526CouponSeen Z n ω).card = i), (n : ℕ∞)

/-- The gaps `T_1, T_2 - T_1, …, T_d - T_{d-1}` (index `i : Fin d` stands for `i+1`). -/
def exam2526CouponGap (Z : ℕ → Ω → Fin d) (i : Fin d) (ω : Ω) : ℕ∞ :=
  exam2526Gaps (fun j => exam2526CouponRecord Z j ω) i

/-- The parameters `(d - i + 1)/d` (index `i : Fin d` stands for `i+1`, so the value is
`(d - i)/d`). -/
def exam2526CouponParam (d : ℕ) (i : ℕ) : ℝ≥0∞ := ((d - i : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹

/-- The law of `T_1 + ⋯ + T_d` with independent `T_i ∼ Geo_{ℕ*}((d-i+1)/d)`:
`N ↦ ∑_{k_1+⋯+k_d = N} ∏ P(T_i = k_i)`. -/
def exam2526CouponLaw (d : ℕ) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : Fin d → ℕ, if ∑ i, k i = N then ∏ i : Fin d, exam2526Geo (exam2526CouponParam d i) (k i)
    else 0

theorem exam2526_couponSeen_eq_stateSeq (Z : ℕ → Ω → Fin d) (n : ℕ) (ω : Ω) :
    exam2526StateSeq (fun V w => insert w V) ∅ Z n ω = exam2526CouponSeen Z n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change insert (Z n ω) (exam2526StateSeq (fun V w => insert w V) ∅ Z n ω) = _
    rw [ih, exam2526CouponSeen, exam2526CouponSeen, Finset.range_add_one, Finset.image_insert]

theorem exam2526_coupon_levelStep :
    Exam2526LevelStep (fun (V : Finset (Fin d)) w => insert w V) Finset.card d (fun i => d - i) := by
  classical
  refine ⟨fun V _ w => ?_, fun V _ => ?_⟩
  · by_cases hw : w ∈ V
    · left; simp [Finset.insert_eq_of_mem hw]
    · right; exact Finset.card_insert_of_notMem hw
  · have : Finset.univ.filter (fun w => (insert w V).card = V.card + 1) = Vᶜ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · intro h hw; rw [Finset.insert_eq_of_mem hw] at h; omega
      · intro hw; exact Finset.card_insert_of_notMem hw
    rw [this, Finset.card_compl, Fintype.card_fin]

theorem exam2526_couponRecord_eq_levelHit (Z : ℕ → Ω → Fin d) {i : ℕ} (hi : 1 ≤ i) (ω : Ω) :
    exam2526CouponRecord Z i ω =
      exam2526LevelHit (fun (V : Finset (Fin d)) w => insert w V) ∅ Z Finset.card i ω := by
  unfold exam2526CouponRecord exam2526LevelHit
  congr 1; funext n
  simp_rw [exam2526_couponSeen_eq_stateSeq]
  have : (1 ≤ n ∧ (exam2526CouponSeen Z n ω).card = i) ↔ (exam2526CouponSeen Z n ω).card = i := by
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨Nat.one_le_iff_ne_zero.mpr (fun hn => ?_), h⟩
      subst hn; simp [exam2526CouponSeen] at h; omega
  rw [iInf_congr_Prop this (fun _ => rfl)]

theorem exam2526_couponTime_eq_record (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d) (ω : Ω) :
    exam2526CouponTime Z ω = exam2526CouponRecord Z d ω := by
  unfold exam2526CouponTime exam2526CouponRecord
  congr 1; funext n
  have : (1 ≤ n ∧ ∀ i, ∃ k < n, Z k ω = i) ↔ (1 ≤ n ∧ (exam2526CouponSeen Z n ω).card = d) := by
    refine and_congr Iff.rfl ?_
    constructor
    · intro h
      have : exam2526CouponSeen Z n ω = Finset.univ := Finset.eq_univ_of_forall (fun i => by
        obtain ⟨k, hk, hz⟩ := h i
        simp only [exam2526CouponSeen, Finset.mem_image, Finset.mem_range]
        exact ⟨k, hk, hz⟩)
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro h i
      have := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin d).symm)
      have hi : i ∈ exam2526CouponSeen Z n ω := this ▸ Finset.mem_univ i
      simp only [exam2526CouponSeen, Finset.mem_image, Finset.mem_range] at hi
      exact hi
  rw [iInf_congr_Prop this (fun _ => rfl)]

end coupon

section indepsum

variable {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] {m : ℕ}

/-- For independent `ℕ`-valued variables with laws `g_i`,
`P(∑ G_i = N) = ∑_{k : ∑ k = N} ∏ g_i(k_i)`. -/
theorem exam2526_indep_sum_law (G : Fin m → Ω' → ℕ) (hG : ∀ i, Measurable (G i))
    (hind : iIndepFun G P') (g : Fin m → ℕ → ℝ≥0∞) (hg : ∀ i n, P' {ω | G i ω = n} = g i n)
    (N : ℕ) :
    P' {ω | ∑ i, G i ω = N} = ∑' k : Fin m → ℕ, if ∑ i, k i = N then ∏ i, g i (k i) else 0 := by
  classical
  have hV : Measurable (fun ω i => G i ω) := measurable_pi_iff.mpr hG
  let E : (Fin m → ℕ) → Set Ω' := fun k => {ω | ∀ i, G i ω = k i}
  have hE : ∀ k, MeasurableSet (E k) := fun k => by
    have : E k = (fun ω i => G i ω) ⁻¹' {k} := by ext ω; simp [E, funext_iff]
    rw [this]; exact hV (measurableSet_singleton k)
  have hS : MeasurableSet {ω | ∑ i, G i ω = N} :=
    ((measurable_of_countable (fun x : Fin m → ℕ => ∑ i, x i)).comp hV) (measurableSet_singleton _)
  have hU : {ω | ∑ i, G i ω = N} = ⋃ k, ({ω | ∑ i, G i ω = N} ∩ E k) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun i => G i ω, h, fun i => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [hU, measure_iUnion]
  · refine tsum_congr (fun k => ?_)
    have hEk : P' (E k) = ∏ i, g i (k i) := by
      have : E k = ⋂ i ∈ (Finset.univ : Finset (Fin m)), G i ⁻¹' {k i} := by ext ω; simp [E]
      rw [this, hind.measure_inter_preimage_eq_mul _ (fun i _ => measurableSet_singleton _)]
      exact Finset.prod_congr rfl (fun i _ => hg i (k i))
    split_ifs with hk
    · rw [← hEk]; congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, E]
      exact ⟨fun h => h.2, fun h => ⟨by simp_rw [h]; exact hk, h⟩⟩
    · refine measure_mono_null (fun ω hω => ?_) measure_empty
      exfalso; apply hk
      have h1 := hω.1; have h2 := hω.2
      simp only [Set.mem_setOf_eq, E] at h1 h2
      simp_rw [h2] at h1; exact h1
  · intro k k' hkk'
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hkk' (funext (fun i => ?_)))
    exact (h1.2 i).symm.trans (h2.2 i)
  · exact fun k => hS.inter (hE k)

end indepsum

section couponmain

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}

theorem exam2526_couponParam_ne_zero {i : ℕ} (hi : i < d) : exam2526CouponParam d i ≠ 0 := by
  unfold exam2526CouponParam
  refine mul_ne_zero (by exact_mod_cast (by omega : d - i ≠ 0)) (ENNReal.inv_ne_zero.mpr
    (ENNReal.natCast_ne_top d))

theorem exam2526_couponParam_le_one (hd : 1 ≤ d) (i : ℕ) : exam2526CouponParam d i ≤ 1 := by
  unfold exam2526CouponParam
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  calc ((d - i : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ≤ (d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ :=
        mul_le_mul_left (by exact_mod_cast Nat.sub_le d i) _
    _ = 1 := ENNReal.mul_inv_cancel hd0 (ENNReal.natCast_ne_top d)

/-- Joint law of the record times: `P(T_{i+1} = k_0 + ⋯ + k_i, i < d) = ∏ Geo((d-i)/d)(k_i)`. -/
theorem exam2526_coupon_records_joint (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) (k : ℕ → ℕ) (hk : ∀ i < d, 1 ≤ k i) :
    P {ω | ∀ i < d, exam2526CouponRecord Z (i + 1) ω = (exam2526Cum k (i + 1) : ℕ∞)} =
      ∏ i ∈ Finset.range d, exam2526Geo (exam2526CouponParam d i) (k i) := by
  have hset : {ω | ∀ i < d, exam2526CouponRecord Z (i + 1) ω = (exam2526Cum k (i + 1) : ℕ∞)} =
      exam2526LevelEvent (fun (V : Finset (Fin d)) w => insert w V) ∅ Z Finset.card k d := by
    ext ω
    simp only [Set.mem_setOf_eq, exam2526LevelEvent]
    refine forall_congr' (fun i => forall_congr' (fun _ => ?_))
    rw [exam2526_couponRecord_eq_levelHit Z (by omega)]
  rw [hset, exam2526_levelEvent_prob P exam2526_coupon_levelStep hmeas hind hunif rfl k d le_rfl hk]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hki := hk i hi'
  unfold exam2526Geo exam2526CouponParam
  rw [if_neg (by omega), exam2526_one_sub_div hd (Nat.sub_le d i)]

theorem exam2526_couponRecord_measurable (Z : ℕ → Ω → Fin d) (hmeas : ∀ n, Measurable (Z n))
    {i : ℕ} (hi : 1 ≤ i) : Measurable (exam2526CouponRecord Z i) := by
  have : exam2526CouponRecord Z i =
      exam2526LevelHit (fun (V : Finset (Fin d)) w => insert w V) ∅ Z Finset.card i :=
    funext (fun ω => exam2526_couponRecord_eq_levelHit Z hi ω)
  rw [this]; exact exam2526_levelHit_measurable hmeas i

theorem exam2526_couponGap_measurable (Z : ℕ → Ω → Fin d) (hmeas : ∀ n, Measurable (Z n))
    (i : Fin d) : Measurable (exam2526CouponGap Z i) := by
  unfold exam2526CouponGap exam2526Gaps
  by_cases hi : (i : ℕ) = 0
  · simp only [hi, if_true]; exact exam2526_couponRecord_measurable Z hmeas le_rfl
  · simp only [hi, if_false]
    exact (measurable_of_countable (fun p : ℕ∞ × ℕ∞ => p.1 - p.2)).comp
      ((exam2526_couponRecord_measurable Z hmeas (by omega)).prodMk
        (exam2526_couponRecord_measurable Z hmeas (by omega)))

/-- Extension of a tuple `Fin d → ℕ` to `ℕ → ℕ` (by `1`). -/
def exam2526ExtTuple {d : ℕ} (k : Fin d → ℕ) (i : ℕ) : ℕ := if h : i < d then k ⟨i, h⟩ else 1

theorem exam2526_coupon_gap_event (Z : ℕ → Ω → Fin d) (k : Fin d → ℕ) (hk : ∀ i, 1 ≤ k i) :
    exam2526JointEvent (exam2526CouponGap Z) k =
      {ω | ∀ i < d, exam2526CouponRecord Z (i + 1) ω =
        (exam2526Cum (exam2526ExtTuple k) (i + 1) : ℕ∞)} := by
  ext ω
  simp only [exam2526JointEvent, Set.mem_setOf_eq, exam2526CouponGap]
  rw [← exam2526_gaps_iff (fun j => exam2526CouponRecord Z j ω) _ d
    (fun i hi => by simp [exam2526ExtTuple, hi, hk])]
  constructor
  · intro h i hi
    have := h ⟨i, hi⟩
    simpa [exam2526ExtTuple, hi] using this
  · intro h i
    have := h i i.isLt
    simpa [exam2526ExtTuple, i.isLt] using this

/-- The gaps `T_1, T_2 - T_1, …` have the product joint law of independent
`Geo_{ℕ*}((d-i+1)/d)` variables. -/
theorem exam2526_coupon_posJointLaw (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) :
    Exam2526PosJointLaw P (exam2526CouponGap Z)
      (fun i => exam2526Geo (exam2526CouponParam d i)) := by
  refine ⟨exam2526_couponGap_measurable Z hmeas, fun i => exam2526_geo_mass
    (exam2526_couponParam_ne_zero i.isLt) (exam2526_couponParam_le_one hd i),
    fun i => exam2526_geo_zero _, fun k hk => ?_⟩
  rw [exam2526_coupon_gap_event Z k hk, exam2526_coupon_records_joint P hd Z hmeas hind hunif _
    (fun i hi => by simp [exam2526ExtTuple, hi, hk]), ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [exam2526ExtTuple, i.isLt]

theorem exam2526_couponTime_on_event (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d) (k : Fin d → ℕ)
    (hk : ∀ i, 1 ≤ k i) {ω : Ω} (hω : ω ∈ exam2526JointEvent (exam2526CouponGap Z) k) :
    exam2526CouponTime Z ω = ((∑ i, k i : ℕ) : ℕ∞) := by
  rw [exam2526_coupon_gap_event Z k hk] at hω
  have := hω (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at this
  rw [exam2526_couponTime_eq_record hd, this]
  congr 1
  unfold exam2526Cum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => by simp [exam2526ExtTuple, i.isLt])

end couponmain

section couponendpoints

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}

theorem Exam2526PosJointLaw.lintegral {m : ℕ} {G : Fin m → Ω → ℕ∞} {g : Fin m → ℕ → ℝ≥0∞}
    (h : Exam2526PosJointLaw P G g) (F : Ω → ℝ≥0∞) (c : (Fin m → ℕ) → ℝ≥0∞)
    (hF : ∀ k, (∀ i, 1 ≤ k i) → ∀ ω ∈ exam2526JointEvent G k, F ω = c k) :
    ∫⁻ ω, F ω ∂P = ∑' k, c k * ∏ i, g i (k i) := by
  classical
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ k, exam2526JointEvent G k := by
    rw [ae_iff]; exact h.compl_null
  rw [← Measure.restrict_eq_self_of_ae_mem hae, lintegral_iUnion
    (fun k => exam2526_jointEvent_measurable h.meas k) exam2526_jointEvent_disjoint]
  refine tsum_congr (fun k => ?_)
  by_cases hk : ∀ i, 1 ≤ k i
  · rw [setLIntegral_congr_fun (exam2526_jointEvent_measurable h.meas k) (fun ω hω => hF k hk ω hω),
      setLIntegral_const, h.all]
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    have hz : ∏ j, g j (k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact h.zero i)
    have hnull : P (exam2526JointEvent G k) = 0 := by rw [h.all, hz]
    rw [hz, mul_zero]
    exact setLIntegral_measure_zero _ _ hnull

/-- Solution of question 2(a), lines 553–557: with `T_i = inf{n ≥ 1 : card{Z_1,…,Z_n} = i}`,
`T_1 = 1 ∼ Geo_{ℕ*}(d/d)` and the gaps `T_1, T_2 - T_1, …, T_d - T_{d-1}` are independent with
`T_{i} - T_{i-1} ∼ Geo_{ℕ*}((d-i+1)/d)` (index `i : Fin d` stands for `i+1`); they are a.s.
finite, and their joint law is the product law. -/
theorem source_exam2526_coupon_gaps (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) :
    (∀ ω, exam2526CouponRecord Z 1 ω = 1) ∧
      (∀ n, exam2526Geo (exam2526CouponParam d 0) n = if n = 1 then 1 else 0) ∧
      iIndepFun (exam2526CouponGap Z) P ∧
      (∀ (i : Fin d) (n : ℕ), P {ω | exam2526CouponGap Z i ω = n} =
        exam2526Geo (exam2526CouponParam d i) n) ∧
      (∀ i : Fin d, P {ω | exam2526CouponGap Z i ω = ⊤} = 0) ∧
      (∀ k : Fin d → ℕ, P {ω | ∀ i, exam2526CouponGap Z i ω = k i} =
        ∏ i : Fin d, exam2526Geo (exam2526CouponParam d i) (k i)) := by
  have h := exam2526_coupon_posJointLaw P hd Z hmeas hind hunif
  refine ⟨fun ω => ?_, fun n => ?_, h.iIndep, h.marginal, h.top_null, h.all⟩
  · unfold exam2526CouponRecord
    refine le_antisymm (iInf₂_le 1 ⟨le_rfl, by simp [exam2526CouponSeen]⟩)
      (le_iInf₂ (fun n hn => by exact_mod_cast hn.1))
  · have : exam2526CouponParam d 0 = 1 := by
      unfold exam2526CouponParam
      rw [Nat.sub_zero]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : d ≠ 0)) (ENNReal.natCast_ne_top d)
    rw [this, exam2526_geo_one]

/-- Question 2(a), lines 248–250: `T` has the law of `T_1 + ⋯ + T_d` with independent
`T_i ∼ Geo_{ℕ*}((d-i+1)/d)`: `T < ∞` a.s., `P(T = N) = exam2526CouponLaw d N`, and for every
family of independent such variables (on any probability space) `P(T_1 + ⋯ + T_d = N)` is the
same number. -/
theorem source_exam2526_coupon_law (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) :
    P {ω | exam2526CouponTime Z ω = ⊤} = 0 ∧
      (∀ N : ℕ, P {ω | exam2526CouponTime Z ω = N} = exam2526CouponLaw d N) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (G : Fin d → Ω' → ℕ), (∀ i, Measurable (G i)) → iIndepFun G P' →
        (∀ i n, P' {ω | G i ω = n} = exam2526Geo (exam2526CouponParam d i) n) →
        ∀ N : ℕ, P' {ω | ∑ i, G i ω = N} = exam2526CouponLaw d N) := by
  classical
  have h := exam2526_coupon_posJointLaw P hd Z hmeas hind hunif
  have hT : Measurable (exam2526CouponTime Z) := by
    have : exam2526CouponTime Z = exam2526CouponRecord Z d :=
      funext (exam2526_couponTime_eq_record hd Z)
    rw [this]; exact exam2526_couponRecord_measurable Z hmeas hd
  refine ⟨?_, fun N => ?_, fun P' _ G hG hindG hG' N => exam2526_indep_sum_law P' G hG hindG _ hG' N⟩
  · rw [h.decomp {ω | exam2526CouponTime Z ω = ⊤} (hT (measurableSet_singleton _))]
    refine ENNReal.tsum_eq_zero.mpr (fun k => ?_)
    by_cases hk : ∀ i, 1 ≤ k i
    · refine measure_mono_null (fun ω hω => ?_) measure_empty
      have := hω.1
      simp only [Set.mem_setOf_eq] at this
      rw [exam2526_couponTime_on_event hd Z k hk hω.2] at this
      exact ENat.coe_ne_top _ this
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      refine measure_mono_null Set.inter_subset_right ?_
      rw [h.all]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact h.zero i)
  · rw [h.decomp {ω | exam2526CouponTime Z ω = N} (hT (measurableSet_singleton _)),
      exam2526CouponLaw]
    refine tsum_congr (fun k => ?_)
    by_cases hk : ∀ i, 1 ≤ k i
    · split_ifs with hN
      · rw [← h.all]; congr 1; ext ω
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun h' => h'.2, fun h' => ⟨by rw [exam2526_couponTime_on_event hd Z k hk h', hN], h'⟩⟩
      · refine measure_mono_null (fun ω hω => ?_) measure_empty
        have := hω.1
        simp only [Set.mem_setOf_eq] at this
        rw [exam2526_couponTime_on_event hd Z k hk hω.2] at this
        exact hN (by exact_mod_cast this)
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      have hz : ∏ j : Fin d, exam2526Geo (exam2526CouponParam d j) (k j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact exam2526_geo_zero _)
      have hnull : P (exam2526JointEvent (exam2526CouponGap Z) k) = 0 := by rw [h.all, hz]
      rw [measure_mono_null Set.inter_subset_right hnull, hz, ite_self]

theorem exam2526_couponParam_inv {i : ℕ} (hi : i < d) :
    (exam2526CouponParam d i)⁻¹ = ENNReal.ofReal ((d : ℝ) / ((d - i : ℕ) : ℝ)) := by
  unfold exam2526CouponParam
  have h1 : ((d - i : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d - i ≠ 0)
  rw [ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)), inv_inv,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast (by omega : 0 < d - i)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, mul_comm, div_eq_mul_inv]

theorem exam2526_sum_inv_reflect (d : ℕ) :
    ∑ i ∈ Finset.range d, (d : ℝ) / ((d - i : ℕ) : ℝ) = (d : ℝ) * (harmonic d : ℝ) := by
  rw [harmonic, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [show d - (d - 1 - i) = i + 1 by omega]
  push_cast; ring

/-- Question 2(a), line 251–253: `E(T) = d ∑_{i=1}^d 1/i`. -/
theorem source_exam2526_coupon_mean (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) :
    ∫⁻ ω, (exam2526CouponTime Z ω : ℝ≥0∞) ∂P =
      ENNReal.ofReal ((d : ℝ) * ∑ i ∈ Finset.Icc 1 d, (1 : ℝ) / i) ∧
      (d : ℝ) * ∑ i ∈ Finset.Icc 1 d, (1 : ℝ) / i = (d : ℝ) * (harmonic d : ℝ) := by
  classical
  have h := exam2526_coupon_posJointLaw P hd Z hmeas hind hunif
  have hH : (d : ℝ) * ∑ i ∈ Finset.Icc 1 d, (1 : ℝ) / i = (d : ℝ) * (harmonic d : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; push_cast; simp [one_div]
  refine ⟨?_, hH⟩
  rw [h.lintegral P (fun ω => (exam2526CouponTime Z ω : ℝ≥0∞)) (fun k => ((∑ i, k i : ℕ) : ℝ≥0∞))
    (fun k hk ω hω => by rw [exam2526_couponTime_on_event hd Z k hk hω]; rfl)]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have hterm : ∀ i : Fin d, ∑' k : Fin d → ℕ, (k i : ℝ≥0∞) *
      ∏ j : Fin d, exam2526Geo (exam2526CouponParam d j) (k j) = (exam2526CouponParam d i)⁻¹ := by
    intro i
    let g' : Fin d → ℕ → ℝ≥0∞ := fun j a =>
      if j = i then (a : ℝ≥0∞) * exam2526Geo (exam2526CouponParam d j) a
      else exam2526Geo (exam2526CouponParam d j) a
    have : ∀ k : Fin d → ℕ, (k i : ℝ≥0∞) * ∏ j : Fin d, exam2526Geo (exam2526CouponParam d j) (k j) =
        ∏ j, g' j (k j) := by
      intro k
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← mul_assoc]
      simp only [g', if_true]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [if_neg (Finset.ne_of_mem_erase hj)]
    simp_rw [this]
    rw [exam2526_tsum_prod_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [g', if_true]
    rw [exam2526_geo_mean (exam2526_couponParam_ne_zero i.isLt) (exam2526_couponParam_le_one hd i),
      Finset.prod_eq_one, mul_one]
    intro j hj
    simp only [if_neg (Finset.ne_of_mem_erase hj)]
    exact exam2526_geo_mass (exam2526_couponParam_ne_zero j.isLt) (exam2526_couponParam_le_one hd j)
  simp_rw [hterm]
  rw [hH, ← exam2526_sum_inv_reflect, Fin.sum_univ_eq_sum_range (fun i => (exam2526CouponParam d i)⁻¹),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  exact Finset.sum_congr rfl (fun i hi => exam2526_couponParam_inv (Finset.mem_range.mp hi))

/-- Lines 252–253: `d ∑_{i=1}^d 1/i = d log d + d γ + o(d)`. -/
theorem source_exam2526_harmonic_asymptotic :
    (fun d : ℕ => (d : ℝ) * ∑ i ∈ Finset.Icc 1 d, (1 : ℝ) / i -
        ((d : ℝ) * Real.log d + d * Real.eulerMascheroniConstant)) =o[Filter.atTop]
      (fun d : ℕ => (d : ℝ)) := by
  have ht := Real.tendsto_harmonic_sub_log
  have h0 : Filter.Tendsto (fun d : ℕ => (harmonic d : ℝ) - Real.log d -
      Real.eulerMascheroniConstant) Filter.atTop (nhds 0) := by
    have := ht.sub_const Real.eulerMascheroniConstant
    rwa [sub_self] at this
  have hlo := (Asymptotics.isBigO_refl (fun d : ℕ => (d : ℝ)) Filter.atTop).mul_isLittleO
    (Asymptotics.isLittleO_one_iff ℝ |>.mpr h0)
  simp only [mul_one] at hlo
  refine hlo.congr_left (fun d => ?_)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]; push_cast; simp only [one_div]; ring

end couponendpoints

end ProSto.Markov
