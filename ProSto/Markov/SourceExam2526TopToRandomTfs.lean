import ProSto.Markov.SourceExam2526TopToRandom
import ProSto.Markov.SourceExam2526CouponGaps
import ProSto.Markov.SourceExam2526Hypercube

/-!
# Top-to-random shuffle: coupon collector and strong stationary time
(exam 2025–2026, problem, questions 4(c), 4(d))

Source: `examen-prosto-2025-2026.tex`, lines 302–308 (questions 4(c), 4(d)) and the solutions,
lines 617–645. The model `Exam2526ShuffleModel` (`X_{k+1} = σ_k X_k`, `σ_k = (U_k, …, 1)`,
`U_k` i.i.d. uniform, independent of `X_0`) and the driver filtration are those of
`SourceExam2526TopToRandom`; positions are `Fin d`, `d = n + 2`, position `j` standing for
`j + 1`, so position `d` is `Fin.last (n+1)` and position `1` is `0`. We assume `X_0 = id`.

* `Hit q = inf{k : X_k(d) = q}` (the source `T_k` for `q = k - 1`), `T = 1 + T_1`;
* the position of the original bottom card is a level process driven by `U`, so the
  generic level-crossing law of `SourceExam2526CouponGaps` gives independent geometric gaps
  `G_i ∼ Geo_{ℕ*}(i/d)` (`source_exam2526_shuffle_gaps`) and the coupon collector law of `T`
  (`source_exam2526_shuffle_coupon`);
* for every `y₀`, the law of `X_k` on `{X_j(d) ≠ y₀, j < k}` is invariant under left
  multiplication by permutations fixing the positions `≤ X_k(d)` (proved by induction with an
  explicit pairing of insertion positions, `exam2526_pairing`), which gives the exchangeability
  of the cards under the original bottom card and `P(T = k, X_k = σ) = P(T = k)/d!`; with the
  slices lemma of `SourceExam2526Hypercube`, `T` is a strong stationary time
  (`source_exam2526_shuffle_tfs`).
-/

open MeasureTheory ProbabilityTheory Equiv
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ProSto.Markov

attribute [local instance] exam2526PermMeasurableSpace

variable {n : ℕ}

section algebra

theorem exam2526_cr_val (w x : Fin (n + 2)) :
    (Fin.cycleRange w x : ℕ) =
      if (x : ℕ) < w then (x : ℕ) + 1 else if (x : ℕ) = w then 0 else (x : ℕ) := by
  rcases lt_trichotomy x w with h | h | h
  · rw [Fin.coe_cycleRange_of_lt h, if_pos (Fin.lt_def.mp h)]
  · subst h; simp
  · rw [Fin.cycleRange_of_gt h, if_neg (by have := Fin.lt_def.mp h; omega),
      if_neg (by have := Fin.lt_def.mp h; omega)]

/-- Values of `σ_w = (w+1, w, …, 1)` (0-indexed): `σ_w 0 = w`, `σ_w j = j - 1` for
`1 ≤ j ≤ w`, `σ_w j = j` for `j > w`. -/
theorem exam2526_cyc_val (w j : Fin (n + 2)) :
    (exam2526Cyc w j : ℕ) =
      if (j : ℕ) = 0 then (w : ℕ) else if (j : ℕ) ≤ w then (j : ℕ) - 1 else (j : ℕ) := by
  have h := exam2526_cr_val w (exam2526Cyc w j)
  have e : Fin.cycleRange w (exam2526Cyc w j) = j := by
    simp [exam2526Cyc]
  rw [e] at h
  have hw := w.isLt
  have hj := j.isLt
  have hx := (exam2526Cyc w j).isLt
  split_ifs at h ⊢ <;> omega

theorem exam2526_fix_gt {y : Fin (n + 2)} {ρ : Perm (Fin (n + 2))}
    (hρ : ∀ j : Fin (n + 2), (j : ℕ) ≤ y → ρ j = j) {c : Fin (n + 2)} (hc : (y : ℕ) < c) :
    (y : ℕ) < ρ c := by
  by_contra h
  have h1 := hρ (ρ c) (by omega)
  have : ρ c = c := ρ.injective h1
  rw [this] at h; omega

/-- Key pairing of the induction (solution of 4(d)): for `ρ` fixing the positions
`≤ y = π(d)`, the term of index `ρ v` for `ρ π` matches the term of index `v` for `π`. -/
theorem exam2526_pairing (π ρ : Perm (Fin (n + 2))) (y : Fin (n + 2)) (hy : π (Fin.last _) = y)
    (hρ : ∀ j : Fin (n + 2), (j : ℕ) ≤ y → ρ j = j) (v : Fin (n + 2)) :
    ((exam2526Cyc (ρ v))⁻¹ * (ρ * π)) (Fin.last _) = ((exam2526Cyc v)⁻¹ * π) (Fin.last _) ∧
      ∃ h : Perm (Fin (n + 2)),
        (∀ j : Fin (n + 2), (j : ℕ) ≤ ((exam2526Cyc v)⁻¹ * π) (Fin.last _) → h j = j) ∧
        (exam2526Cyc (ρ v))⁻¹ * (ρ * π) = h * ((exam2526Cyc v)⁻¹ * π) := by
  have hρy : ρ y = y := hρ y le_rfl
  have hcyc_inv : ∀ w : Fin (n + 2), (exam2526Cyc w)⁻¹ = Fin.cycleRange w := by
    intro w; simp [exam2526Cyc]
  refine ⟨?_, (exam2526Cyc (ρ v))⁻¹ * ρ * exam2526Cyc v, ?_, by group⟩
  · simp only [Perm.mul_apply, hy, hρy, hcyc_inv]
    rcases Nat.lt_or_ge (y : ℕ) v with hv | hv
    · have hu := exam2526_fix_gt hρ hv
      apply Fin.ext
      rw [exam2526_cr_val, exam2526_cr_val]
      split_ifs <;> omega
    · rw [hρ v hv]
  · intro j hj
    simp only [Perm.mul_apply, hy, hcyc_inv] at hj ⊢
    suffices key : ρ (exam2526Cyc v j) = exam2526Cyc (ρ v) j by
      rw [key]; simp [exam2526Cyc]
    apply Fin.ext
    rw [exam2526_cr_val v y] at hj
    rcases Nat.lt_or_ge (y : ℕ) v with hv | hv
    · have hu := exam2526_fix_gt hρ hv
      rw [exam2526_cyc_val (ρ v) j]
      by_cases hj0 : (j : ℕ) = 0
      · have : exam2526Cyc v j = v := by
          apply Fin.ext; rw [exam2526_cyc_val, if_pos hj0]
        rw [this, if_pos hj0]
      · have hval : (exam2526Cyc v j : ℕ) = (j : ℕ) - 1 := by
          rw [exam2526_cyc_val, if_neg hj0, if_pos (by split_ifs at hj <;> omega)]
        rw [hρ _ (by rw [hval]; split_ifs at hj <;> omega), hval, if_neg hj0,
          if_pos (by split_ifs at hj <;> omega)]
    · have hvv : ρ v = v := hρ v hv
      rw [hvv]
      have hle : (exam2526Cyc v j : ℕ) ≤ y := by
        rw [exam2526_cyc_val]; split_ifs at hj ⊢ <;> omega
      rw [hρ _ hle]

end algebra

namespace Exam2526ShuffleModel

variable {Ω : Type*} [MeasurableSpace Ω] (M : Exam2526ShuffleModel Ω n)

/-- Position `X_k(d)` of the card initially at the bottom (position `d`, here `Fin.last`). -/
def bot (k : ℕ) (ω : Ω) : Fin (n + 2) := M.X k ω (Fin.last (n + 1))

theorem X_dep {k : ℕ} {ω ω' : Ω} (h : M.pre k ω = M.pre k ω') :
    ∀ j ≤ k, M.X j ω = M.X j ω' := by
  intro j hj
  induction j with
  | zero => exact congrArg Prod.fst h
  | succ j ih =>
    change exam2526Cyc (M.U j ω) * M.X j ω = exam2526Cyc (M.U j ω') * M.X j ω'
    rw [ih (by omega)]
    congr 2
    exact congrFun (congrArg Prod.snd h) ⟨j, by omega⟩

/-- An event determined by `(X_0, U_0, …, U_{k-1})`. -/
def Det (k : ℕ) (A : Set Ω) : Prop := ∀ ω ω', M.pre k ω = M.pre k ω' → (ω ∈ A ↔ ω' ∈ A)

theorem det_eq {k : ℕ} {A : Set Ω} (hA : M.Det k A) : A = M.pre k ⁻¹' (M.pre k '' A) := by
  ext ω
  constructor
  · intro h; exact ⟨ω, h, rfl⟩
  · rintro ⟨ω', h', he⟩; exact (hA ω' ω he).mp h'

theorem det_inter_X {k : ℕ} {A : Set Ω} (hA : M.Det k A) (j : ℕ) (hj : j ≤ k) (x : Perm (Fin (n + 2))) :
    M.Det k (A ∩ {ω | M.X j ω = x}) := by
  intro ω ω' h
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [hA ω ω' h, M.X_dep h j hj]

theorem det_measurable {k : ℕ} {A : Set Ω} (hA : M.Det k A) : MeasurableSet[M.filtration k] A := by
  rw [M.det_eq hA]
  exact ⟨_, MeasurableSet.of_discrete, rfl⟩

/-- One step: `P(A, X_{k+1} = π) = ∑_u P(A, X_k = σ_u⁻¹ π)/d` for `A` determined by the
drivers up to time `k`. -/
theorem one_step (k : ℕ) (A : Set Ω) (hA : M.Det k A) (π : Perm (Fin (n + 2))) :
    M.P (A ∩ {ω | M.X (k + 1) ω = π}) =
      ∑ u, M.P (A ∩ {ω | M.X k ω = (exam2526Cyc u)⁻¹ * π}) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hU : A ∩ {ω | M.X (k + 1) ω = π} =
      ⋃ u ∈ (Finset.univ : Finset (Fin (n + 2))),
        (A ∩ {ω | M.X k ω = (exam2526Cyc u)⁻¹ * π}) ∩ {ω | M.U k ω ∈ ({u} : Finset (Fin (n + 2)))} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨M.U k ω, ⟨h1, ?_⟩, rfl⟩
      rw [← h2]; change M.X k ω = (exam2526Cyc (M.U k ω))⁻¹ * (exam2526Cyc (M.U k ω) * M.X k ω)
      group
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      change exam2526Cyc (M.U k ω) * M.X k ω = π
      rw [h3, h2]; group
  have hmeas : ∀ u : Fin (n + 2), MeasurableSet
      ((A ∩ {ω | M.X k ω = (exam2526Cyc u)⁻¹ * π}) ∩
        {ω | M.U k ω ∈ ({u} : Finset (Fin (n + 2)))}) := by
    intro u
    refine (M.filtration.le k _ (M.det_measurable (M.det_inter_X hA k le_rfl _))).inter ?_
    exact M.mU k (Finset.measurableSet _)
  rw [hU, measure_biUnion_finset _ (fun u _ => hmeas u)]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    have hd := M.det_eq (M.det_inter_X hA k le_rfl ((exam2526Cyc u)⁻¹ * π))
    conv_lhs => rw [hd]
    rw [M.past_next, ← hd, Finset.card_singleton, Nat.cast_one, one_mul]
  · intro u _ v _ huv
    refine Set.disjoint_left.mpr (fun ω h1 h2 => huv ?_)
    have a := h1.2; have b := h2.2
    simp only [Set.mem_setOf_eq, Finset.mem_singleton] at a b
    exact a.symm.trans b

/-- The event `{X_j(d) ≠ y₀ for all j < k}`. -/
def notYet (y0 : Fin (n + 2)) (k : ℕ) : Set Ω := {ω | ∀ j < k, M.bot j ω ≠ y0}

theorem notYet_det (y0 : Fin (n + 2)) (k : ℕ) : M.Det k (M.notYet y0 k) := by
  intro ω ω' h
  simp only [notYet, bot, Set.mem_setOf_eq]
  exact forall_congr' (fun j => forall_congr' (fun hj => by rw [M.X_dep h j hj.le]))

theorem notYet_det_succ (y0 : Fin (n + 2)) (k : ℕ) : M.Det k (M.notYet y0 (k + 1)) := by
  intro ω ω' h
  simp only [notYet, bot, Set.mem_setOf_eq]
  exact forall_congr' (fun j => forall_congr' (fun hj => by rw [M.X_dep h j (by omega)]))

theorem notYet_succ (y0 : Fin (n + 2)) (k : ℕ) (x : Perm (Fin (n + 2))) :
    M.notYet y0 (k + 1) ∩ {ω | M.X k ω = x} =
      if x (Fin.last _) ≠ y0 then M.notYet y0 k ∩ {ω | M.X k ω = x} else ∅ := by
  ext ω
  simp only [notYet, bot, Set.mem_inter_iff, Set.mem_setOf_eq]
  split_ifs with hx
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun j hj => h1 j (by omega), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · rw [h2]; exact hx
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h1 k (by omega) (by rw [h2]; exact not_not.mp hx)

/-- Solution of 4(d), lines 637–640 (exchangeability of the cards under the original bottom
card): for every `y₀`, `k` and every `ρ` fixing the positions `≤ π(d)`,
`P(X_j(d) ≠ y₀ ∀ j < k, X_k = π) = P(X_j(d) ≠ y₀ ∀ j < k, X_k = ρ π)`. -/
theorem notYet_invariant (h0 : ∀ ω, M.X0 ω = 1) (y0 : Fin (n + 2)) :
    ∀ (k : ℕ) (π ρ : Perm (Fin (n + 2))), (∀ j : Fin (n + 2), (j : ℕ) ≤ π (Fin.last _) → ρ j = j) →
      M.P (M.notYet y0 k ∩ {ω | M.X k ω = π}) = M.P (M.notYet y0 k ∩ {ω | M.X k ω = ρ * π}) := by
  intro k
  induction k with
  | zero =>
    intro π ρ hρ
    have hX : ∀ x, M.notYet y0 0 ∩ {ω | M.X 0 ω = x} = if x = 1 then Set.univ else ∅ := by
      intro x
      ext ω
      simp only [notYet, Set.mem_inter_iff, Set.mem_setOf_eq, Nat.not_lt_zero, false_imp_iff,
        implies_true, true_and]
      change M.X0 ω = x ↔ _
      rw [h0]
      split_ifs with hx
      · simp [hx]
      · simp [Ne.symm hx]
    rw [hX, hX]
    by_cases hπ : π = 1
    · subst hπ
      have : ρ = 1 := by
        ext j; simp only [Perm.coe_one, id_eq] at hρ ⊢
        rw [hρ j (by simp; omega)]
      simp [this]
    · have hρπ : ρ * π ≠ 1 := by
        intro he
        have hπ' : π = ρ⁻¹ := eq_inv_of_mul_eq_one_right he
        have hl : π (Fin.last _) = Fin.last _ := by
          have h1 := hρ (π (Fin.last _)) le_rfl
          have h2 : ρ (π (Fin.last _)) = Fin.last _ := by
            rw [hπ']; simp
          exact h1.symm.trans h2
        apply hπ
        rw [hπ']
        have : ρ = 1 := by
          ext j; simp only [Perm.coe_one, id_eq]
          rw [hρ j (by rw [hl]; simp; omega)]
        simp [this]
      rw [if_neg hπ, if_neg hρπ]
  | succ k ih =>
    intro π ρ hρ
    rw [M.one_step k _ (M.notYet_det_succ y0 k), M.one_step k _ (M.notYet_det_succ y0 k)]
    simp_rw [M.notYet_succ]
    conv_rhs => rw [← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    obtain ⟨hl, h, hh, heq⟩ := exam2526_pairing π ρ _ rfl hρ v
    rw [hl, heq]
    split_ifs with hc
    · rw [ih _ h hh]
    · rfl

/-- The bottom-card position as a recursive sequence driven by `U`. -/
abbrev botStep : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) := fun y u => exam2526Cyc u y

/-- Level of the bottom card: number of positions it has gone up. -/
abbrev botLevel : Fin (n + 2) → ℕ := fun y => n + 1 - (y : ℕ)

theorem stateSeq_eq_bot (h0 : ∀ ω, M.X0 ω = 1) (k : ℕ) (ω : Ω) :
    exam2526StateSeq (botStep (n := n)) (Fin.last (n + 1)) M.U k ω = M.bot k ω := by
  induction k with
  | zero => simp [exam2526StateSeq, bot, X, h0]
  | succ k ih =>
    change exam2526Cyc (M.U k ω) (exam2526StateSeq (botStep (n := n)) (Fin.last (n + 1)) M.U k ω) = _
    rw [ih]; rfl

theorem bot_levelStep :
    Exam2526LevelStep (botStep (n := n)) (botLevel (n := n)) (n + 1) (fun i => i + 1) := by
  classical
  refine ⟨fun y hy u => ?_, fun y hy => ?_⟩
  · simp only [botStep, botLevel] at hy ⊢
    have := exam2526_cyc_val u y
    have hyl := y.isLt
    split_ifs at this <;> omega
  · simp only [botStep, botLevel] at hy ⊢
    have : Finset.univ.filter (fun u : Fin (n + 2) => n + 1 - ((exam2526Cyc u y : Fin (n + 2)) : ℕ) =
        n + 1 - (y : ℕ) + 1) = Finset.Ici y := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      have := exam2526_cyc_val u y
      have hyl := y.isLt
      rw [Fin.le_def]
      split_ifs at this <;> omega
    rw [this, Fin.card_Ici]
    omega

/-- Source line 306 (and solution line 617): `T_k = inf{n ∈ ℕ : X_n(d) = k}`, here with the
0-indexed position `q` (`q = k - 1`). -/
def Hit (q : Fin (n + 2)) (ω : Ω) : ℕ∞ := ⨅ (k : ℕ) (_ : M.bot k ω = q), (k : ℕ∞)

theorem Hit_eq_levelHit (h0 : ∀ ω, M.X0 ω = 1) (q : Fin (n + 2)) (ω : Ω) :
    M.Hit q ω = exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U (botLevel (n := n))
      (n + 1 - (q : ℕ)) ω := by
  unfold Hit exam2526LevelHit
  congr 1; funext k
  rw [M.stateSeq_eq_bot h0]
  have : (M.bot k ω = q) ↔ botLevel (M.bot k ω) = n + 1 - (q : ℕ) := by
    simp only [botLevel]
    have := (M.bot k ω).isLt; have := q.isLt
    rw [Fin.ext_iff]; omega
  rw [iInf_congr_Prop this (fun _ => rfl)]

theorem Hit_eq_iff (h0 : ∀ ω, M.X0 ω = 1) (q : Fin (n + 2)) (m : ℕ) (ω : Ω) :
    M.Hit q ω = m ↔ M.bot m ω = q ∧ ∀ j < m, M.bot j ω ≠ q := by
  rw [M.Hit_eq_levelHit h0, exam2526_levelHit_eq_iff]
  simp only [M.stateSeq_eq_bot h0, botLevel]
  have hq := q.isLt
  have e : ∀ y : Fin (n + 2), (n + 1 - (y : ℕ) = n + 1 - (q : ℕ)) ↔ y = q := by
    intro y; have := y.isLt; rw [Fin.ext_iff]; omega
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(e _).mp h1, fun j hj hc => h2 j hj ((e _).mpr hc)⟩
  · rintro ⟨h1, h2⟩; exact ⟨(e _).mpr h1, fun j hj hc => h2 j hj ((e _).mp hc)⟩

theorem Hit_last (h0 : ∀ ω, M.X0 ω = 1) (ω : Ω) : M.Hit (Fin.last (n + 1)) ω = 0 := by
  have := (M.Hit_eq_iff h0 (Fin.last (n + 1)) 0 ω).mpr ⟨by simp [bot, X, h0], fun j hj => by omega⟩
  exact_mod_cast this

/-- `T := 1 + T_1` with `T_1 = inf{n : X_n(d) = 1}` (source lines 304–307). -/
def T (ω : Ω) : WithTop ℕ := (1 + M.Hit 0 ω : ℕ∞)

theorem T_eq_iff (h0 : ∀ ω, M.X0 ω = 1) (k : ℕ) (ω : Ω) :
    M.T ω = (k : WithTop ℕ) ↔ ∃ m, k = m + 1 ∧ ω ∈ M.notYet 0 m ∩ {ω | M.bot m ω = 0} := by
  simp only [Set.mem_inter_iff, notYet, Set.mem_setOf_eq]
  change (1 + M.Hit 0 ω : ℕ∞) = ((k : ℕ) : ℕ∞) ↔ _
  induction hv : M.Hit 0 ω using ENat.recTopCoe with
  | top =>
    constructor
    · intro h; simp at h
    · rintro ⟨m, -, h1, h2⟩
      have := (M.Hit_eq_iff h0 0 m ω).mpr ⟨h2, h1⟩
      rw [hv] at this; exact absurd this (by simp)
  | coe x =>
    have hx := (M.Hit_eq_iff h0 0 x ω).mp hv
    constructor
    · intro h
      have : x + 1 = k := by
        have h' : ((1 + x : ℕ) : ℕ∞) = (k : ℕ∞) := by exact_mod_cast h
        have := ENat.coe_inj.mp h'; omega
      exact ⟨x, this.symm, hx.2, hx.1⟩
    · rintro ⟨m, rfl, h1, h2⟩
      have hm := (M.Hit_eq_iff h0 0 m ω).mpr ⟨h2, h1⟩
      rw [hv] at hm
      have : x = m := by exact_mod_cast hm
      subst this
      push_cast; ring

theorem T_le_iff (h0 : ∀ ω, M.X0 ω = 1) (k : ℕ) (ω : Ω) :
    M.T ω ≤ (k : WithTop ℕ) ↔ ∃ j < k, M.bot j ω = 0 := by
  change (1 + M.Hit 0 ω : ℕ∞) ≤ ((k : ℕ) : ℕ∞) ↔ _
  induction hv : M.Hit 0 ω using ENat.recTopCoe with
  | top =>
    constructor
    · intro h; simp at h
    · rintro ⟨j, -, hj⟩
      by_cases h : ∃ j, M.bot j ω = 0
      · have := (M.Hit_eq_iff h0 0 (Nat.find h) ω).mpr ⟨Nat.find_spec h,
          fun i hi => Nat.find_min h hi⟩
        rw [hv] at this; exact absurd this (by simp)
      · exact absurd ⟨j, hj⟩ h
  | coe x =>
    have hx := (M.Hit_eq_iff h0 0 x ω).mp hv
    constructor
    · intro h
      have : 1 + x ≤ k := by
        have h' : ((1 + x : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast h
        exact ENat.coe_le_coe.mp h'
      exact ⟨x, by omega, hx.1⟩
    · rintro ⟨j, hj, hj0⟩
      have hxj : x ≤ j := by
        by_contra hc; exact hx.2 j (by omega) hj0
      exact_mod_cast (by omega : 1 + x ≤ k)

/-- `T` is a stopping time for the driver filtration `σ(X_0, U_0, …, U_{k-1})`. -/
theorem isStoppingTime (h0 : ∀ ω, M.X0 ω = 1) : IsStoppingTime M.filtration M.T := by
  intro k
  have : {ω | M.T ω ≤ k} = {ω | ∃ j < k, M.bot j ω = 0} := by
    ext ω; exact M.T_le_iff h0 k ω
  change MeasurableSet[M.filtration k] {ω | M.T ω ≤ k}
  rw [this]
  refine M.det_measurable (fun ω ω' h => ?_)
  simp only [Set.mem_setOf_eq, bot]
  exact exists_congr (fun j => and_congr_right (fun hj => by rw [M.X_dep h j hj.le]))

/-- `{T = m+1} ∩ {X_{m+1} = π}` has a probability not depending on `π`. -/
theorem slice_indep (h0 : ∀ ω, M.X0 ω = 1) (k : ℕ) (π : Perm (Fin (n + 2))) :
    M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = π}) = M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = 1}) := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have e : {ω | M.T ω = (k : WithTop ℕ)} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [M.T_eq_iff h0]; rintro ⟨m, hm, -⟩; omega
    rw [e]; simp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hT : {ω | M.T ω = ((m + 1 : ℕ) : WithTop ℕ)} = M.notYet 0 m ∩ {ω | M.bot m ω = 0} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [M.T_eq_iff h0]
    constructor
    · rintro ⟨m', hm', h⟩; rw [show m = m' by omega]; exact h
    · intro h; exact ⟨m, rfl, h⟩
  have hdet : M.Det m (M.notYet 0 m ∩ {ω | M.bot m ω = 0}) := by
    intro ω ω' h
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, bot]
    rw [M.notYet_det 0 m ω ω' h, M.X_dep h m le_rfl]
  have hsec : ∀ x : Perm (Fin (n + 2)), M.notYet 0 m ∩ {ω | M.bot m ω = 0} ∩ {ω | M.X m ω = x} =
      if x (Fin.last _) = 0 then M.notYet 0 m ∩ {ω | M.X m ω = x} else ∅ := by
    intro x
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, bot]
    split_ifs with hx
    · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hx⟩, h.2⟩⟩
    · simp only [Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, h1⟩ h2; rw [h2] at h1; exact hx h1
  -- the common value
  set xs : Perm (Fin (n + 2)) := swap 0 (Fin.last (n + 1))
  have hxs : xs (Fin.last _) = 0 := swap_apply_right _ _
  have hval : ∀ π : Perm (Fin (n + 2)), M.P (M.notYet 0 m ∩ {ω | M.bot m ω = 0} ∩
      {ω | M.X (m + 1) ω = π}) = M.P (M.notYet 0 m ∩ {ω | M.X m ω = xs}) *
        ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro π
    rw [M.one_step m _ hdet]
    simp_rw [hsec]
    rw [Finset.sum_eq_single (π (Fin.last _))]
    · have h1 : ((exam2526Cyc (π (Fin.last _)))⁻¹ * π) (Fin.last _) = 0 := by
        simp [exam2526Cyc]
      rw [if_pos h1]
      congr 1
      set x := (exam2526Cyc (π (Fin.last _)))⁻¹ * π
      have := M.notYet_invariant h0 0 m x (xs * x⁻¹) (fun j hj => by
        rw [h1] at hj
        have hj0 : j = 0 := Fin.ext (by simpa using hj)
        subst hj0
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, hxs])
      rw [this]; congr 3; group
    · intro u _ hu
      rw [if_neg]
      · simp
      · simp only [Perm.mul_apply, exam2526Cyc, inv_inv]
        intro hc
        apply hu
        apply Fin.ext
        have := congrArg Fin.val hc
        rw [exam2526_cr_val] at this
        simp only [Fin.val_zero] at this
        split_ifs at this <;> omega
    · simp
  rw [hT, hval, hval]

/-- `P(T = k, X_k = π) = P(T = k)/d!`. -/
theorem slice_uniform (h0 : ∀ ω, M.X0 ω = 1) (k : ℕ) (π : Perm (Fin (n + 2))) :
    M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = π}) =
      M.P {ω | M.T ω = k} * ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹ := by
  have hTk : MeasurableSet {ω | M.T ω = k} :=
    M.filtration.le k _ ((M.isStoppingTime h0).measurableSet_eq k)
  have hsum := exam2526_measure_eq_tsum M.filteredMarkov k _ hTk
  simp_rw [M.slice_indep h0 k _] at hsum
  rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe] at hsum
  rw [hsum, M.slice_indep h0 k π, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel
    (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

/-- The gaps `G_i = T_{d-i} - T_{d-i+1}`, `1 ≤ i ≤ d-1` (`T_d = 0`); the index `i : Fin (d-1)`
stands for `i+1`. -/
def gap (i : Fin (n + 1)) (ω : Ω) : ℕ∞ :=
  M.Hit ⟨n - i, by omega⟩ ω - M.Hit ⟨n + 1 - i, by omega⟩ ω

theorem gap_eq (h0 : ∀ ω, M.X0 ω = 1) (i : Fin (n + 1)) (ω : Ω) :
    M.gap i ω = exam2526Gaps (fun j => exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U
      (botLevel (n := n)) j ω) i := by
  unfold gap exam2526Gaps
  rw [M.Hit_eq_levelHit h0, M.Hit_eq_levelHit h0]
  simp only
  rw [show n + 1 - (n - (i : ℕ)) = i + 1 by omega, show n + 1 - (n + 1 - (i : ℕ)) = i by omega]
  split_ifs with hi
  · rw [hi]
    have h00 : exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U (botLevel (n := n)) 0 ω = 0 := by
      have := (exam2526_levelHit_eq_iff (botStep (n := n)) (Fin.last (n + 1)) M.U
        (botLevel (n := n)) 0 0 ω).mpr ⟨by simp [exam2526StateSeq], fun j hj => by omega⟩
      exact_mod_cast this
    rw [h00, tsub_zero]
  · rfl

/-- The parameters `i/d` (index `i : Fin (d-1)` stands for `i+1`). -/
def gapParam (n : ℕ) (i : ℕ) : ℝ≥0∞ := ((i + 1 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹

theorem Hit_measurable (h0 : ∀ ω, M.X0 ω = 1) (q : Fin (n + 2)) : Measurable (M.Hit q) := by
  have : M.Hit q = exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U (botLevel (n := n))
      (n + 1 - (q : ℕ)) := funext (M.Hit_eq_levelHit h0 q)
  rw [this]; exact exam2526_levelHit_measurable M.mU _

theorem gap_posJointLaw (h0 : ∀ ω, M.X0 ω = 1) :
    Exam2526PosJointLaw M.P M.gap (fun i => exam2526Geo (gapParam n i)) := by
  have := M.prob
  have hd0 : ((n + 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  refine ⟨fun i => ?_, fun i => exam2526_geo_mass ?_ ?_, fun i => exam2526_geo_zero _, fun k hk => ?_⟩
  · exact (measurable_of_countable (fun p : ℕ∞ × ℕ∞ => p.1 - p.2)).comp
      ((M.Hit_measurable h0 _).prodMk (M.Hit_measurable h0 _))
  · exact mul_ne_zero (by exact_mod_cast (by omega : (i : ℕ) + 1 ≠ 0))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  · calc gapParam n i ≤ ((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ :=
          mul_le_mul_left (by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ n + 2)) _
      _ = 1 := ENNReal.mul_inv_cancel hd0 (ENNReal.natCast_ne_top _)
  · have hev : exam2526JointEvent M.gap k = exam2526LevelEvent (botStep (n := n)) (Fin.last (n + 1))
        M.U (botLevel (n := n)) (exam2526ExtTuple k) (n + 1) := by
      ext ω
      simp only [exam2526JointEvent, exam2526LevelEvent, Set.mem_setOf_eq, M.gap_eq h0]
      rw [← exam2526_gaps_iff (fun j => exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U
        (botLevel (n := n)) j ω) (exam2526ExtTuple k) (n + 1)
        (fun i hi => by simp [exam2526ExtTuple, hi, hk])]
      constructor
      · intro h i hi; simpa [exam2526ExtTuple, hi] using h ⟨i, hi⟩
      · intro h i; simpa [exam2526ExtTuple, i.isLt] using h i i.isLt
    rw [hev, exam2526_levelEvent_prob M.P bot_levelStep M.mU M.indU M.unifU (by simp) _ (n + 1)
      le_rfl (fun i hi => by simp [exam2526ExtTuple, hi, hk]), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [exam2526ExtTuple, i.isLt, dite_true, Fin.eta]
    unfold exam2526Geo gapParam
    rw [if_neg (by have := hk i; omega), exam2526_one_sub_div (by omega) (by omega)]

theorem T1_on_event (h0 : ∀ ω, M.X0 ω = 1) (k : Fin (n + 1) → ℕ) (hk : ∀ i, 1 ≤ k i) {ω : Ω}
    (hω : ω ∈ exam2526JointEvent M.gap k) : M.Hit 0 ω = ((∑ i, k i : ℕ) : ℕ∞) := by
  have hev : ω ∈ {ω | ∀ i < n + 1, exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U
      (botLevel (n := n)) (i + 1) ω = (exam2526Cum (exam2526ExtTuple k) (i + 1) : ℕ∞)} := by
    simp only [exam2526JointEvent, Set.mem_setOf_eq, M.gap_eq h0] at hω ⊢
    rw [← exam2526_gaps_iff (fun j => exam2526LevelHit (botStep (n := n)) (Fin.last (n + 1)) M.U
        (botLevel (n := n)) j ω) (exam2526ExtTuple k) (n + 1)
        (fun i hi => by simp [exam2526ExtTuple, hi, hk])]
    intro i hi; simpa [exam2526ExtTuple, hi] using hω ⟨i, hi⟩
  have := hev n (by omega)
  rw [M.Hit_eq_levelHit h0, show n + 1 - ((0 : Fin (n + 2)) : ℕ) = n + 1 by simp, this]
  congr 1
  unfold exam2526Cum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => by simp [exam2526ExtTuple, i.isLt])

theorem T_on_event (h0 : ∀ ω, M.X0 ω = 1) (k : Fin (n + 1) → ℕ) (hk : ∀ i, 1 ≤ k i) {ω : Ω}
    (hω : ω ∈ exam2526JointEvent M.gap k) : M.T ω = ((1 + ∑ i, k i : ℕ) : WithTop ℕ) := by
  change (1 + M.Hit 0 ω : ℕ∞) = ((1 + ∑ i, k i : ℕ) : ℕ∞)
  rw [M.T1_on_event h0 k hk hω]; push_cast; rfl

theorem T_top_null (h0 : ∀ ω, M.X0 ω = 1) : M.P {ω | M.T ω = ⊤} = 0 := by
  have := M.prob
  have h := M.gap_posJointLaw h0
  have hT : MeasurableSet {ω | M.T ω = ⊤} := by
    have : {ω | M.T ω = ⊤} = {ω | M.Hit 0 ω = ⊤} := by
      ext ω; simp only [Set.mem_setOf_eq]
      change (1 + M.Hit 0 ω : ℕ∞) = ⊤ ↔ _
      simp
    rw [this]; exact M.Hit_measurable h0 0 (measurableSet_singleton _)
  rw [h.decomp _ hT]
  refine ENNReal.tsum_eq_zero.mpr (fun k => ?_)
  by_cases hk : ∀ i, 1 ≤ k i
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    have := hω.1
    simp only [Set.mem_setOf_eq] at this
    rw [M.T_on_event h0 k hk hω.2] at this
    exact WithTop.coe_ne_top this
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    refine measure_mono_null Set.inter_subset_right ?_
    rw [h.all]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact h.zero i)

/-- The law of `T = 1 + T_1`: `P(T = N) = ∑_{k} [1 + ∑ k = N] ∏ Geo(i/d)(k_i)`. -/
theorem T_law (h0 : ∀ ω, M.X0 ω = 1) (N : ℕ) :
    M.P {ω | M.T ω = (N : WithTop ℕ)} =
      ∑' k : Fin (n + 1) → ℕ, if 1 + ∑ i, k i = N then ∏ i : Fin (n + 1), exam2526Geo (gapParam n i) (k i)
        else 0 := by
  have := M.prob
  have h := M.gap_posJointLaw h0
  have hT : MeasurableSet {ω | M.T ω = (N : WithTop ℕ)} :=
    M.filtration.le N _ ((M.isStoppingTime h0).measurableSet_eq N)
  rw [h.decomp _ hT]
  refine tsum_congr (fun k => ?_)
  by_cases hk : ∀ i, 1 ≤ k i
  · split_ifs with hN
    · rw [← h.all]; congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun h' => h'.2, fun h' => ⟨by rw [M.T_on_event h0 k hk h', hN], h'⟩⟩
    · refine measure_mono_null (fun ω hω => ?_) measure_empty
      have := hω.1
      simp only [Set.mem_setOf_eq] at this
      rw [M.T_on_event h0 k hk hω.2] at this
      exact hN (by exact_mod_cast this)
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    have hz : ∏ j : Fin (n + 1), exam2526Geo (gapParam n j) (k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact exam2526_geo_zero _)
    have hnull : M.P (exam2526JointEvent M.gap k) = 0 := by rw [h.all, hz]
    rw [measure_mono_null Set.inter_subset_right hnull, hz, ite_self]

end Exam2526ShuffleModel

/-- Reindexing: the coupon collector law with `d = n + 2` coupons is the law of
`1 + G_1 + ⋯ + G_{d-1}` with independent `G_i ∼ Geo_{ℕ*}(i/d)`. -/
theorem exam2526_couponLaw_shift (N : ℕ) :
    exam2526CouponLaw (n + 2) N = ∑' k : Fin (n + 1) → ℕ, if 1 + ∑ i, k i = N then
      ∏ i : Fin (n + 1), exam2526Geo (Exam2526ShuffleModel.gapParam n i) (k i) else 0 := by
  classical
  unfold exam2526CouponLaw
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => ℕ)).tsum_eq]
  have hsum : ∀ (a : ℕ) (k : Fin (n + 1) → ℕ), ∑ i, (Fin.cons a k : Fin (n + 2) → ℕ) i =
      a + ∑ j, k j := fun a k => Fin.sum_cons a k
  have hprod : ∀ (a : ℕ) (k : Fin (n + 1) → ℕ), ∏ i : Fin (n + 2),
      exam2526Geo (exam2526CouponParam (n + 2) i) ((Fin.cons a k : Fin (n + 2) → ℕ) i) =
      exam2526Geo (exam2526CouponParam (n + 2) ((0 : Fin (n + 2)) : ℕ)) a *
        ∏ j : Fin (n + 1), exam2526Geo (exam2526CouponParam (n + 2) (j.succ : ℕ)) (k j) := by
    intro a k; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp_rw [hsum, hprod]
  rw [ENNReal.tsum_prod']
  have hp0 : exam2526CouponParam (n + 2) ((0 : Fin (n + 2)) : ℕ) = 1 := by
    unfold exam2526CouponParam
    simp only [Fin.val_zero, Nat.sub_zero]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : n + 2 ≠ 0)) (ENNReal.natCast_ne_top _)
  simp_rw [hp0, exam2526_geo_one]
  rw [tsum_eq_single 1 (fun a ha => by
    refine ENNReal.tsum_eq_zero.mpr (fun k => ?_)
    split_ifs <;> simp_all)]
  rw [← (Equiv.arrowCongr Fin.revPerm (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr (fun k => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp, if_true, one_mul]
  have hs : ∑ j : Fin (n + 1), (k ∘ Fin.revPerm.symm) j = ∑ i, k i :=
    Fintype.sum_equiv Fin.revPerm.symm _ _ (fun _ => rfl)
  have hp : ∏ j : Fin (n + 1), exam2526Geo (exam2526CouponParam (n + 2) (j.succ : ℕ))
      ((k ∘ Fin.revPerm.symm) j) = ∏ i : Fin (n + 1), exam2526Geo (Exam2526ShuffleModel.gapParam n i) (k i) := by
    refine Fintype.prod_equiv Fin.revPerm.symm _ _ (fun j => ?_)
    simp only [Function.comp_apply]
    congr 1
    unfold exam2526CouponParam Exam2526ShuffleModel.gapParam
    congr 2
    simp [Fin.revPerm, Fin.val_rev]
    omega
  rw [hs, hp]

section endpoints

variable {Ω : Type*} [MeasurableSpace Ω] (M : Exam2526ShuffleModel Ω n)

/-- Question 4(c), lines 302–303: from now on `X_0 = id = (1)⋯(d)`; in particular `X_0(d) = d`. -/
theorem source_exam2526_shuffle_initial (h0 : ∀ ω, M.X0 ω = 1) (ω : Ω) :
    M.X 0 ω = 1 ∧ M.X 0 ω (Fin.last (n + 1)) = Fin.last (n + 1) := by
  refine ⟨h0 ω, ?_⟩
  change M.X0 ω _ = _
  rw [h0]; rfl

/-- Question 4(c), lines 304–306: `T_1 = inf{n ∈ ℕ : X_n(d) = 1}` (position `1` is `0 : Fin d`)
is the first time the card initially at the bottom reaches the top; `T = 1 + T_1`. -/
theorem source_exam2526_shuffle_T1 (h0 : ∀ ω, M.X0 ω = 1) (ω : Ω) :
    (∀ m : ℕ, M.Hit 0 ω = m ↔
      M.X m ω (Fin.last (n + 1)) = 0 ∧ ∀ j < m, M.X j ω (Fin.last (n + 1)) ≠ 0) ∧
    (M.Hit 0 ω = ⊤ ↔ ∀ j, M.X j ω (Fin.last (n + 1)) ≠ 0) ∧
    (M.T ω = (1 + M.Hit 0 ω : ℕ∞)) := by
  refine ⟨fun m => M.Hit_eq_iff h0 0 m ω, ?_, rfl⟩
  constructor
  · intro h j hj
    by_cases hex : ∃ j, M.bot j ω = 0
    · have := (M.Hit_eq_iff h0 0 (Nat.find hex) ω).mpr ⟨Nat.find_spec hex,
        fun i hi => Nat.find_min hex hi⟩
      rw [h] at this; exact absurd this (by simp)
    · exact hex ⟨j, hj⟩
  · intro h
    unfold Exam2526ShuffleModel.Hit
    simp only [Exam2526ShuffleModel.bot, h, iInf_false, iInf_top]

/-- Question 4(c), line 307: `T = 1 + T_1` is a coupon collector: `T < ∞` a.s. and
`P(T = N) = exam2526CouponLaw d N` (the law of `T_1 + ⋯ + T_d`, `T_i ∼ Geo_{ℕ*}((d-i+1)/d)`
independent), which is the law of the coupon collector time of question 2 for any i.i.d.
uniform sequence on `{1,…,d}`. -/
theorem source_exam2526_shuffle_coupon (h0 : ∀ ω, M.X0 ω = 1) :
    M.P {ω | M.T ω = ⊤} = 0 ∧
      (∀ N : ℕ, M.P {ω | M.T ω = (N : WithTop ℕ)} = exam2526CouponLaw (n + 2) N) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : ℕ → Ω' → Fin (n + 2)), (∀ k, Measurable (Z k)) → iIndepFun Z P' →
        (∀ k i, P' (Z k ⁻¹' {i}) = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) →
        P' {ω | exam2526CouponTime Z ω = ⊤} = 0 ∧
        ∀ N : ℕ, M.P {ω | M.T ω = (N : WithTop ℕ)} = P' {ω | exam2526CouponTime Z ω = N}) := by
  have hlaw : ∀ N : ℕ, M.P {ω | M.T ω = (N : WithTop ℕ)} = exam2526CouponLaw (n + 2) N := by
    intro N; rw [M.T_law h0, exam2526_couponLaw_shift]
  refine ⟨M.T_top_null h0, hlaw, fun P' _ Z hZ hind hunif => ?_⟩
  obtain ⟨hc1, hc2, -⟩ := source_exam2526_coupon_law.{_, 0} P' (by omega) Z hZ hind hunif
  exact ⟨hc1, fun N => by rw [hlaw, hc2]⟩

/-- Question 4(d), line 308, with the solution lines 637–645: `T = 1 + T_1` is a strong
stationary time for the driver filtration: a stopping time, `T < ∞` a.s., `X_T` uniform on
`Σ_d` and independent of `T`. -/
theorem source_exam2526_shuffle_tfs (h0 : ∀ ω, M.X0 ω = 1) :
    Exam2526StrongStationaryTime M.P M.filtration M.X
      (fun _ => ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) M.T := by
  have := M.prob
  exact exam2526_tfs_of_slices M.P M.filtration M.X _ M.T (M.isStoppingTime h0)
    (fun k y => M.filteredMarkov.measurableSet_eq k y) (M.T_top_null h0)
    (fun k y => M.slice_uniform h0 k y)

/-- Solution of 4(c), lines 617–633: with `T_k = inf{n : X_n(d) = k}` (`T_d = 0`), the gaps
`G_i = T_{d-i} - T_{d-i+1}`, `1 ≤ i ≤ d-1`, are independent, `G_i ∼ Geo_{ℕ*}(i/d)`, a.s. finite,
and `T_1 = G_1 + ⋯ + G_{d-1}` a.s. (index `i : Fin (d-1)` stands for `i+1`). -/
theorem source_exam2526_shuffle_gaps (h0 : ∀ ω, M.X0 ω = 1) :
    (∀ ω, M.Hit (Fin.last (n + 1)) ω = 0) ∧
      iIndepFun M.gap M.P ∧
      (∀ (i : Fin (n + 1)) (k : ℕ), M.P {ω | M.gap i ω = k} =
        exam2526Geo (((i + 1 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) k) ∧
      (∀ i : Fin (n + 1), M.P {ω | M.gap i ω = ⊤} = 0) ∧
      (∀ᵐ ω ∂M.P, M.Hit 0 ω = ∑ i, M.gap i ω) := by
  have := M.prob
  have h := M.gap_posJointLaw h0
  refine ⟨M.Hit_last h0, h.iIndep, h.marginal, h.top_null, ?_⟩
  have hae : ∀ᵐ ω ∂M.P, ω ∈ ⋃ k, exam2526JointEvent M.gap k := by
    rw [ae_iff]; exact h.compl_null
  have hpos : ∀ᵐ ω ∂M.P, ∀ k : Fin (n + 1) → ℕ, ω ∈ exam2526JointEvent M.gap k → ∀ i, 1 ≤ k i := by
    refine ae_all_iff.mpr (fun k => ?_)
    by_cases hk : ∀ i, 1 ≤ k i
    · exact Filter.Eventually.of_forall (fun _ _ => hk)
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      have hnull : M.P (exam2526JointEvent M.gap k) = 0 := by
        rw [h.all]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show k i = 0 by omega]; exact h.zero i)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω h' using absurd h' hω
  filter_upwards [hae, hpos] with ω hω hp
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
  rw [M.T1_on_event h0 k (hp k hk) hk, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => (hk i).symm)

/-- Solution of 4(d), lines 637–645: conditionally on `T_k = m` (the original bottom card first
reaches position `k`, i.e. `q = k - 1`), the order of the cards below it is invariant under every
permutation `ρ` of the positions below `k`; hence `P(X_T = σ, T = k)` does not depend on `σ`,
equals `P(T = k)/d!`, and `T` and `X_T` are independent with `X_T` uniform. -/
theorem source_exam2526_shuffle_exchangeable (h0 : ∀ ω, M.X0 ω = 1) :
    (∀ (q : Fin (n + 2)) (m : ℕ) (π ρ : Perm (Fin (n + 2))), π (Fin.last (n + 1)) = q →
      (∀ j : Fin (n + 2), (j : ℕ) ≤ q → ρ j = j) →
      M.P ({ω | M.Hit q ω = m} ∩ {ω | M.X m ω = π}) =
        M.P ({ω | M.Hit q ω = m} ∩ {ω | M.X m ω = ρ * π})) ∧
    (∀ (k : ℕ) (π π' : Perm (Fin (n + 2))),
      M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = π}) = M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = π'})) ∧
    (∀ (k : ℕ) (π : Perm (Fin (n + 2))),
      M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = π}) =
        M.P {ω | M.T ω = k} * ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) ∧
    IndepFun M.T (stoppedValue M.X M.T) M.P ∧
    (∀ π, M.P (stoppedValue M.X M.T ⁻¹' {π}) = ((Fintype.card (Perm (Fin (n + 2))) : ℝ≥0∞))⁻¹) := by
  have htfs := source_exam2526_shuffle_tfs M h0
  refine ⟨fun q m π ρ hπ hρ => ?_, fun k π π' => by rw [M.slice_indep h0, M.slice_indep h0 k π'],
    M.slice_uniform h0, htfs.indep, htfs.law⟩
  have hev : ∀ x : Perm (Fin (n + 2)), x (Fin.last (n + 1)) = q →
      {ω | M.Hit q ω = m} ∩ {ω | M.X m ω = x} = M.notYet q m ∩ {ω | M.X m ω = x} := by
    intro x hx
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, M.Hit_eq_iff h0, Exam2526ShuffleModel.notYet,
      Exam2526ShuffleModel.bot]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨by rw [h3, hx], h2⟩, h3⟩
  rw [hev π hπ, hev (ρ * π) (by rw [Perm.mul_apply, hπ]; exact hρ q le_rfl)]
  exact M.notYet_invariant h0 q m π ρ (fun j hj => hρ j (by rw [hπ] at hj; exact hj))

end endpoints

end ProSto.Markov
