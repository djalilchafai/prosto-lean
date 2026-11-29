import Mathlib

/-!
# Bernoulli process, jump times and i.i.d. geometric inter-jump durations

Source: `ch-poisson.tex`, lines 38–61 (section "Processus de Bernoulli et lois
géométriques"). On an arbitrary probability space, `(Y_n)_{n ≥ 1}` are i.i.d. of law
`Bin(1,p) = pδ_1 + (1-p)δ_0`, `p ∈ (0,1]`; `B_0 = 0`, `B_n = Y_1 + ⋯ + Y_n`; the jump times
are defined literally by `T_0 = 0`, `T_{n+1} = inf {k > T_n : B_k ≠ B_{T_n}}` with values in
`ℕ ∪ {∞}` (`inf ∅ = ∞`, no junk value), and `E_n = T_n - T_{n-1}`.
Main results: a.s. finiteness, `T_n` is the time of the `n`-th success, the `E_n` are i.i.d.
`Geo_{ℕ*}(p)` of mean `1/p`, `T_n = E_1 + ⋯ + E_n`, `B_n = ∑_{m ≥ 1} 1_{T_m ≤ n}`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourceENat_sInf_image_le_iff (S : Set ℕ) (k : ℕ) :
    sInf ((fun j : ℕ => (j : ℕ∞)) '' S) ≤ (k : ℕ∞) ↔ ∃ j ∈ S, j ≤ k := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS] at h
    · obtain ⟨j, hj, hjeq⟩ := csInf_mem (hS.image (fun j : ℕ => (j : ℕ∞)))
      refine ⟨j, hj, ?_⟩
      rw [← hjeq] at h
      exact Nat.cast_le.mp h
  · rintro ⟨j, hj, hjk⟩
    exact (sInf_le (Set.mem_image_of_mem (fun j : ℕ => (j : ℕ∞)) hj)).trans (Nat.cast_le.mpr hjk)

/-- `B_n = Y_1 + ⋯ + Y_n` (so `B_0 = 0`). -/
def sourceBernoulliPath (y : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, y j

/-- `T_0 = 0` and `T_{n+1} = inf {k > T_n : b_k ≠ b_{T_n}}`, with `inf ∅ = ∞`. -/
def sourceJumpTime (b : ℕ → ℕ) : ℕ → ℕ∞
  | 0 => 0
  | n + 1 => ENat.recTopCoe ⊤
      (fun t : ℕ => sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | t < k ∧ b k ≠ b t}))
      (sourceJumpTime b n)

/-- `E_n = T_n - T_{n-1}` (used for `n ≥ 1`). -/
def sourceInterJump (b : ℕ → ℕ) (n : ℕ) : ℕ∞ :=
  sourceJumpTime b n - sourceJumpTime b (n - 1)

/-- Paths starting at `0` with increments in `{0,1}`. -/
def SourceUnitStepPath (b : ℕ → ℕ) : Prop := b 0 = 0 ∧ ∀ k, b k ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 1

theorem sourceBernoulliPath_zero (y : ℕ → ℕ) : sourceBernoulliPath y 0 = 0 := by
  simp [sourceBernoulliPath]

theorem sourceBernoulliPath_succ (y : ℕ → ℕ) (k : ℕ) :
    sourceBernoulliPath y (k + 1) = sourceBernoulliPath y k + y (k + 1) := by
  simp only [sourceBernoulliPath]
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem sourceBernoulliPath_unitStep (y : ℕ → ℕ) (hy : ∀ j, 1 ≤ j → y j ≤ 1) :
    SourceUnitStepPath (sourceBernoulliPath y) := by
  refine ⟨sourceBernoulliPath_zero y, fun k => ?_⟩
  rw [sourceBernoulliPath_succ]
  have := hy (k + 1) (by omega)
  omega

theorem SourceUnitStepPath.mono {b : ℕ → ℕ} (hb : SourceUnitStepPath b) : Monotone b :=
  monotone_nat_of_le_succ (fun k => (hb.2 k).1)

theorem sourceJumpTime_zero (b : ℕ → ℕ) : sourceJumpTime b 0 = 0 := rfl

theorem sourceJumpTime_succ_top (b : ℕ → ℕ) (m : ℕ) (h : sourceJumpTime b m = ⊤) :
    sourceJumpTime b (m + 1) = ⊤ := by
  simp only [sourceJumpTime, h, ENat.recTopCoe_top]

theorem sourceJumpTime_succ_coe (b : ℕ → ℕ) (m t : ℕ) (h : sourceJumpTime b m = t) :
    sourceJumpTime b (m + 1) =
      sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | t < k ∧ b k ≠ b t}) := by
  simp only [sourceJumpTime, h, ENat.recTopCoe_natCast]

/-- The counting/jump-time duality: `T_m ≤ k ↔ m ≤ B_k`. -/
theorem sourceJumpTime_le_iff {b : ℕ → ℕ} (hb : SourceUnitStepPath b) :
    ∀ m k : ℕ, sourceJumpTime b m ≤ k ↔ m ≤ b k := by
  have hmono := hb.mono
  intro m
  induction m with
  | zero => intro k; simp [sourceJumpTime_zero]
  | succ m ih =>
    intro k
    by_cases htop : sourceJumpTime b m = ⊤
    · rw [sourceJumpTime_succ_top b m htop]
      constructor
      · intro h; simp at h
      · intro h
        have := (ih k).2 (by omega)
        rw [htop] at this
        simp at this
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
      have hbt : b t = m := by
        have h1 : m ≤ b t := (ih t).1 (by rw [← ht])
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · subst h0; rw [hb.1] at h1 ⊢; omega
        · have h2 : ¬ (m ≤ b (t - 1)) := by
            rw [← ih (t - 1), ← ht]
            exact_mod_cast (show ¬ t ≤ t - 1 by omega)
          have h3 := (hb.2 (t - 1)).2
          rw [show t - 1 + 1 = t by omega] at h3
          omega
      rw [sourceJumpTime_succ_coe b m t ht.symm, sourceENat_sInf_image_le_iff]
      constructor
      · rintro ⟨j, ⟨htj, hne⟩, hjk⟩
        have h1 := hmono htj.le
        have h2 := hmono hjk
        omega
      · intro h
        refine ⟨k, ⟨?_, ?_⟩, le_rfl⟩
        · by_contra hkt
          push Not at hkt
          have := hmono hkt
          omega
        · omega

/-- At a finite jump time `T_m = t`, the path value is `B_t = m`. -/
theorem sourceJumpTime_path_at {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (m t : ℕ)
    (ht : sourceJumpTime b m = t) : b t = m := by
  have h1 : m ≤ b t := (sourceJumpTime_le_iff hb m t).1 (by rw [ht])
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0; rw [hb.1] at h1 ⊢; omega
  · have h2 : ¬ (m ≤ b (t - 1)) := by
      rw [← sourceJumpTime_le_iff hb m (t - 1), ht]
      exact_mod_cast (show ¬ t ≤ t - 1 by omega)
    have h3 := (hb.2 (t - 1)).2
    rw [show t - 1 + 1 = t by omega] at h3
    omega

theorem sourceJumpTime_mono {b : ℕ → ℕ} (hb : SourceUnitStepPath b) :
    Monotone (sourceJumpTime b) := by
  refine monotone_nat_of_le_succ (fun m => ?_)
  by_cases h : sourceJumpTime b (m + 1) = ⊤
  · rw [h]; exact le_top
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hs, sourceJumpTime_le_iff hb]
    have := (sourceJumpTime_le_iff hb (m + 1) s).1 (by rw [hs])
    omega

theorem sourceJumpTime_lt_succ {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (m t : ℕ)
    (ht : sourceJumpTime b m = t) : (t : ℕ∞) < sourceJumpTime b (m + 1) := by
  rw [lt_iff_not_ge, sourceJumpTime_le_iff hb, sourceJumpTime_path_at hb m t ht]
  omega


theorem SourceUnitStepPath.le_self {b : ℕ → ℕ} (hb : SourceUnitStepPath b) : ∀ k, b k ≤ k := by
  intro k
  induction k with
  | zero => rw [hb.1]
  | succ k ih => have := (hb.2 k).2; omega

/-- Duality for the strict inequality: `B_k = m ↔ T_m ≤ k < T_{m+1}`. -/
theorem sourcePath_eq_iff_jumpTime {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (k m : ℕ) :
    b k = m ↔ sourceJumpTime b m ≤ k ∧ (k : ℕ∞) < sourceJumpTime b (m + 1) := by
  rw [lt_iff_not_ge, sourceJumpTime_le_iff hb, sourceJumpTime_le_iff hb]
  omega

/-- `B_n = ∑_{m ≥ 1} 1_{T_m ≤ n}`. -/
theorem sourcePath_eq_tsum_indicator {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (n : ℕ) :
    ((b n : ℕ) : ℝ≥0∞) = ∑' m : ℕ, (if sourceJumpTime b (m + 1) ≤ n then (1 : ℝ≥0∞) else 0) := by
  have h : ∀ m : ℕ, (if sourceJumpTime b (m + 1) ≤ n then (1 : ℝ≥0∞) else 0) =
      if m < b n then 1 else 0 := by
    intro m
    have := sourceJumpTime_le_iff hb (m + 1) n
    by_cases hm : m < b n
    · rw [if_pos (this.2 (by omega)), if_pos hm]
    · rw [if_neg (fun h => hm (by have := this.1 h; omega)), if_neg hm]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range (b n))]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_true_of_mem (fun x hx => Finset.mem_range.mp hx), Finset.card_range]
  · intro m hm
    simp only [Finset.mem_range] at hm
    simp [hm]

/-- For `n ≥ 1`, `T_n = t` iff `t ≥ 1`, the `t`-th increment is a success and `B_t = n`. -/
theorem sourceJumpTime_eq_iff_success {y : ℕ → ℕ} (hy : ∀ j, 1 ≤ j → y j ≤ 1) (n t : ℕ)
    (hn : 1 ≤ n) :
    sourceJumpTime (sourceBernoulliPath y) n = t ↔
      1 ≤ t ∧ y t = 1 ∧ sourceBernoulliPath y t = n := by
  have hb := sourceBernoulliPath_unitStep y hy
  constructor
  · intro ht
    have h1 := sourceJumpTime_path_at hb n t ht
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [sourceBernoulliPath_zero] at h1; omega
      · exact h0
    have h2 : ¬ (n ≤ sourceBernoulliPath y (t - 1)) := by
      rw [← sourceJumpTime_le_iff hb n (t - 1), ht]
      exact_mod_cast (show ¬ t ≤ t - 1 by omega)
    have h3 := sourceBernoulliPath_succ y (t - 1)
    rw [show t - 1 + 1 = t by omega] at h3
    have := hy t ht1
    refine ⟨ht1, ?_, h1⟩
    omega
  · rintro ⟨ht1, hyt, hbt⟩
    have h3 := sourceBernoulliPath_succ y (t - 1)
    rw [show t - 1 + 1 = t by omega] at h3
    have hle : sourceJumpTime (sourceBernoulliPath y) n ≤ t :=
      (sourceJumpTime_le_iff hb n t).2 hbt.ge
    have hnle : ¬ sourceJumpTime (sourceBernoulliPath y) n ≤ (t - 1 : ℕ) := by
      rw [sourceJumpTime_le_iff hb]; omega
    by_cases htop : sourceJumpTime (sourceBernoulliPath y) n = ⊤
    · rw [htop] at hle; simp at hle
    · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hs] at hle hnle ⊢
      have h1 : s ≤ t := by exact_mod_cast hle
      have h2 : ¬ s ≤ t - 1 := by exact_mod_cast hnle
      congr 1
      omega

/-- The success-count profile `c_k = #{1 ≤ i ≤ n : t_i ≤ k}` of prescribed jump times. -/
def sourceJumpProfile (t : ℕ → ℕ) (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i => t i ≤ k)).card

theorem sourceJumpProfile_unitStep {t : ℕ → ℕ} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ) :
    SourceUnitStepPath (sourceJumpProfile t n) := by
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · simp only [sourceJumpProfile, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Icc]
    intro i hi
    have := ht (show 0 < i by omega)
    omega
  · apply Finset.card_le_card
    intro i
    simp only [Finset.mem_filter]
    intro h; exact ⟨h.1, by omega⟩
  · have hsub : (Finset.Icc 1 n).filter (fun i => t i ≤ k + 1) ⊆
        (Finset.Icc 1 n).filter (fun i => t i ≤ k) ∪
          (Finset.Icc 1 n).filter (fun i => t i = k + 1) := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_union]
      rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (t i) (k + 1) with h | h
      · left; exact ⟨h1, by omega⟩
      · right; exact ⟨h1, by omega⟩
    have hone : ((Finset.Icc 1 n).filter (fun i => t i = k + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact ht.injective (ha.2.trans hb.2.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      unfold sourceJumpProfile; omega))

theorem sourceJumpProfile_at {t : ℕ → ℕ} (ht : StrictMono t) (n i : ℕ) (hi : i ≤ n) :
    sourceJumpProfile t n (t i) = i := by
  unfold sourceJumpProfile
  rw [show (Finset.Icc 1 n).filter (fun i' => t i' ≤ t i) = Finset.Icc 1 i by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_Icc, ht.le_iff_le]
    omega]
  simp

theorem sourceJumpProfile_below {t : ℕ → ℕ} (ht : StrictMono t) (n i s : ℕ) (hi : 1 ≤ i)
    (hs : s < t i) : sourceJumpProfile t n s < i := by
  unfold sourceJumpProfile
  have hsub : (Finset.Icc 1 n).filter (fun i' => t i' ≤ s) ⊆ Finset.Icc 1 (i - 1) := by
    intro i'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    intro h
    have : i' < i := ht.lt_iff_lt.mp (lt_of_le_of_lt h.2 hs)
    omega
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  omega

theorem sourceJumpProfile_le (t : ℕ → ℕ) (n k : ℕ) : sourceJumpProfile t n k ≤ n := by
  unfold sourceJumpProfile
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem enat_eq_coe_of_le_of_not_le (x : ℕ∞) (t : ℕ) (h1 : x ≤ t)
    (h2 : ¬ x ≤ (t - 1 : ℕ)) (ht : 1 ≤ t) : x = t := by
  by_cases htop : x = ⊤
  · rw [htop] at h1; simp at h1
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hs] at h1 h2 ⊢
    have h1' : s ≤ t := by exact_mod_cast h1
    have h2' : ¬ s ≤ t - 1 := by exact_mod_cast h2
    congr 1; omega

/-- Pathwise cylinder identity: prescribing `T_1,…,T_n` and no further jump up to `N ≥ t_n`
amounts to prescribing the path up to `N` to be the profile `c`. -/
theorem sourceJumpTimes_eq_iff_profile {b : ℕ → ℕ} (hb : SourceUnitStepPath b)
    {t : ℕ → ℕ} (ht : StrictMono t) (ht0 : t 0 = 0) (n N : ℕ) (hN : t n ≤ N) :
    ((∀ i ≤ n, sourceJumpTime b i = t i) ∧ ¬ sourceJumpTime b (n + 1) ≤ N) ↔
      ∀ k ≤ N, b k = sourceJumpProfile t n k := by
  constructor
  · rintro ⟨hT, hlast⟩ k hk
    have hbn : b k ≤ n := by
      by_contra h
      exact hlast ((sourceJumpTime_le_iff hb (n + 1) N).2
        (by have := hb.mono hk; omega))
    unfold sourceJumpProfile
    rw [Finset.filter_congr (q := fun i => i ≤ b k)]
    · rw [show (Finset.Icc 1 n).filter (fun i => i ≤ b k) = Finset.Icc 1 (b k) by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      simp
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [← sourceJumpTime_le_iff hb, hT i hi.2]
      exact (Nat.cast_le (α := ℕ∞)).symm
  · intro hc
    have htn : ∀ i ≤ n, t i ≤ N := fun i hi => (ht.monotone hi).trans hN
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [ht0]; rfl
      · have hti : 1 ≤ t i := by have := ht hpos; omega
        apply enat_eq_coe_of_le_of_not_le _ _ _ _ hti
        · rw [sourceJumpTime_le_iff hb, hc _ (htn i hi), sourceJumpProfile_at ht n i hi]
        · rw [sourceJumpTime_le_iff hb, hc _ (by have := htn i hi; omega)]
          have := sourceJumpProfile_below ht n i (t i - 1) hpos (by omega)
          omega
    · rw [sourceJumpTime_le_iff hb, hc N le_rfl]
      have := sourceJumpProfile_le t n N
      omega

/-- Path prescription in terms of the increments `y_{j+1}` (`j < N`). -/
theorem sourceBernoulliPath_eq_profile_iff (y : ℕ → ℕ) {c : ℕ → ℕ} (hc : SourceUnitStepPath c)
    (N : ℕ) :
    (∀ k ≤ N, sourceBernoulliPath y k = c k) ↔ ∀ j < N, y (j + 1) = c (j + 1) - c j := by
  constructor
  · intro h j hj
    have h1 := h (j + 1) hj
    have h2 := h j hj.le
    rw [sourceBernoulliPath_succ] at h1
    omega
  · intro h k hk
    induction k with
    | zero => rw [sourceBernoulliPath_zero, hc.1]
    | succ k ih =>
      rw [sourceBernoulliPath_succ, ih (by omega), h k (by omega)]
      have := (hc.2 k).1
      omega

/-- Product of the increment weights along a unit-step profile. -/
theorem sourceUnitStep_prod_weights {c : ℕ → ℕ} (hc : SourceUnitStepPath c) (w : ℕ → ℝ≥0∞)
    (N : ℕ) :
    ∏ j ∈ Finset.range N, w (c (j + 1) - c j) = w 1 ^ c N * w 0 ^ (N - c N) := by
  induction N with
  | zero => simp [hc.1]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 := (hc.2 N).1
    have h2 := (hc.2 N).2
    have h3 := hc.le_self N
    rcases (show c (N + 1) = c N ∨ c (N + 1) = c N + 1 by omega) with h | h
    · rw [h, Nat.sub_self, show N + 1 - c N = (N - c N) + 1 by omega, pow_succ]
      ring
    · rw [h, show c N + 1 - c N = 1 by omega, show N + 1 - (c N + 1) = N - c N by omega,
        pow_succ]
      ring

theorem sourceENat_sInf_image_eq_coe_iff (S : Set ℕ) (s : ℕ) :
    sInf ((fun j : ℕ => (j : ℕ∞)) '' S) = (s : ℕ∞) ↔ s ∈ S ∧ ∀ k ∈ S, s ≤ k := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS] at h
    · obtain ⟨j, hj, hjeq⟩ := csInf_mem (hS.image (fun j : ℕ => (j : ℕ∞)))
      have hjs : j = s := by rw [h] at hjeq; exact Nat.cast_injective hjeq
      subst hjs
      refine ⟨hj, fun k hk => ?_⟩
      have := sInf_le (Set.mem_image_of_mem (fun j : ℕ => (j : ℕ∞)) hk)
      rw [h] at this
      exact_mod_cast this
  · rintro ⟨hs, hmin⟩
    apply le_antisymm (sInf_le (Set.mem_image_of_mem (fun j : ℕ => (j : ℕ∞)) hs))
    apply le_sInf
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (hmin k hk)

theorem sourceENat_sInf_image_eq_top_iff (S : Set ℕ) :
    sInf ((fun j : ℕ => (j : ℕ∞)) '' S) = ⊤ ↔ S = ∅ := by
  rw [sInf_eq_top]
  constructor
  · intro h
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hk
    exact ENat.natCast_ne_top k (h _ (Set.mem_image_of_mem _ hk))
  · rintro rfl
    simp

theorem sourceJumpTime_succ_eq_coe_iff (b : ℕ → ℕ) (m s : ℕ) :
    sourceJumpTime b (m + 1) = s ↔ ∃ t : ℕ, sourceJumpTime b m = t ∧ t < s ∧ b s ≠ b t ∧
      ∀ k, t < k → k < s → b k = b t := by
  by_cases htop : sourceJumpTime b m = ⊤
  · rw [sourceJumpTime_succ_top b m htop, htop]
    simp
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
    rw [sourceJumpTime_succ_coe b m t ht.symm, sourceENat_sInf_image_eq_coe_iff, ← ht]
    constructor
    · rintro ⟨⟨hts, hne⟩, hmin⟩
      refine ⟨t, rfl, hts, hne, fun k hk1 hk2 => ?_⟩
      by_contra hne'
      have := hmin k ⟨hk1, hne'⟩
      omega
    · rintro ⟨t', ht', hts, hne, hmin⟩
      have : t' = t := by exact_mod_cast ht'.symm
      subst this
      refine ⟨⟨hts, hne⟩, fun k hk => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hk.2 (hmin k hk.1 hlt)

theorem sourceJumpTime_succ_eq_top_iff (b : ℕ → ℕ) (m : ℕ) :
    sourceJumpTime b (m + 1) = ⊤ ↔ sourceJumpTime b m = ⊤ ∨
      ∃ t : ℕ, sourceJumpTime b m = t ∧ ∀ k, t < k → b k = b t := by
  by_cases htop : sourceJumpTime b m = ⊤
  · simp [sourceJumpTime_succ_top b m htop, htop]
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
    rw [sourceJumpTime_succ_coe b m t ht.symm, sourceENat_sInf_image_eq_top_iff, ← ht]
    simp only [ENat.natCast_ne_top, false_or, Nat.cast_inj, exists_eq_left']
    constructor
    · intro h k hk
      by_contra hne
      have : k ∈ ({k : ℕ | t < k ∧ b k ≠ b t} : Set ℕ) := ⟨hk, hne⟩
      rw [h] at this
      exact this
    · intro h
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact h k


/-- A family of countable-valued variables whose finite-dimensional joint point probabilities
factorize along a common probability law `ν` is i.i.d. of law `ν`. -/
theorem sourceIIndepFun_of_jointPointMass {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) (ν : Measure α) [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (g : ℕ → α),
      P {ω | ∀ i < n, X i ω = g i} = ∏ i ∈ Finset.range n, ν {g i}) :
    iIndepFun X P ∧ ∀ i, P.map (X i) = ν := by
  classical
  have hmeasA : ∀ A : Set α, MeasurableSet A := fun A => (Set.to_countable A).measurableSet
  have hmeasE : ∀ (n : ℕ) (S : ℕ → Set α), MeasurableSet {ω | ∀ i < n, X i ω ∈ S i} :=
    fun n S => measurableSet_setOfPred.2 (Measurable.forall fun i => measurable_const.imp
      (measurableSet_setOfPred.1 ((hX i) (hmeasA (S i)))))
  -- the interpolation between point events and set events
  have key : ∀ n k, k ≤ n → ∀ (A : ℕ → Set α) (g : ℕ → α),
      P {ω | ∀ i < n, X i ω ∈ (if i < k then A i else {g i})} =
        ∏ i ∈ Finset.range n, ν (if i < k then A i else {g i}) := by
    intro n k
    induction k with
    | zero =>
      intro _ A g
      simpa using h n g
    | succ k ih =>
      intro hk A g
      have hkn : k ∈ Finset.range n := Finset.mem_range.2 (by omega)
      have hset : {ω | ∀ i < n, X i ω ∈ (if i < k + 1 then A i else {g i})} =
          ⋃ a ∈ A k, {ω | ∀ i < n, X i ω ∈
            (if i < k then A i else {Function.update g k a i})} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hω
          refine ⟨X k ω, by simpa using hω k (by omega), fun i hi => ?_⟩
          rcases lt_trichotomy i k with hik | hik | hik
          · simpa [hik, show i < k + 1 by omega] using hω i hi
          · subst hik; simp
          · have := hω i hi
            simp only [show ¬ i < k + 1 by omega, ite_false] at this
            simpa [show ¬ i < k by omega, Function.update_of_ne (show i ≠ k by omega)] using this
        · rintro ⟨a, ha, hω⟩ i hi
          rcases lt_trichotomy i k with hik | hik | hik
          · simpa [hik, show i < k + 1 by omega] using hω i hi
          · subst hik
            have := hω i hi
            simp only [lt_irrefl, ite_false, Function.update_self, Set.mem_singleton_iff] at this
            simpa [this] using ha
          · have := hω i hi
            simp only [show ¬ i < k by omega, ite_false,
              Function.update_of_ne (show i ≠ k by omega)] at this
            simpa [show ¬ i < k + 1 by omega] using this
      rw [hset, measure_biUnion (Set.to_countable _)]
      · have hterm : ∀ a : A k,
            P {ω | ∀ i < n, X i ω ∈ (if i < k then A i else {Function.update g k a i})} =
              ν {(a : α)} * ∏ i ∈ (Finset.range n).erase k,
                ν (if i < k + 1 then A i else {g i}) := by
          intro a
          rw [ih (by omega) A (Function.update g k a), ← Finset.mul_prod_erase _ _ hkn]
          congr 1
          · simp
          · apply Finset.prod_congr rfl
            intro i hi
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hik with h1 | h1
            · simp [h1, show i < k + 1 by omega]
            · simp [show ¬ i < k by omega, show ¬ i < k + 1 by omega,
                Function.update_of_ne hik]
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_right, ← Finset.mul_prod_erase _ _ hkn]
        congr 1
        · simp only [lt_add_iff_pos_right, Nat.lt_one_iff, ite_true]
          rw [← measure_biUnion (Set.to_countable _)]
          · simp
          · intro a _ b _ hab
            simpa using hab
          · intro a _; exact measurableSet_singleton a
      · intro a _ b _ hab
        refine Set.disjoint_left.2 (fun ω h1 h2 => hab ?_)
        have e1 := h1 k (Finset.mem_range.1 hkn)
        have e2 := h2 k (Finset.mem_range.1 hkn)
        simp only [lt_irrefl, ite_false, Function.update_self, Set.mem_singleton_iff] at e1 e2
        exact e1.symm.trans e2
      · intro a _; exact hmeasE n _
  have hinst : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := measure_univ (μ := ν)
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at this
    exact zero_ne_one this
  have full : ∀ n (A : ℕ → Set α), P {ω | ∀ i < n, X i ω ∈ A i} =
      ∏ i ∈ Finset.range n, ν (A i) := by
    intro n A
    have := key n n le_rfl A (fun _ => Classical.arbitrary α)
    have e1 : {ω | ∀ i < n, X i ω ∈ (if i < n then A i else {Classical.arbitrary α})} =
        {ω | ∀ i < n, X i ω ∈ A i} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact forall₂_congr (fun i hi => by simp [hi])
    rw [e1] at this
    rw [this]
    exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_range.1 hi])
  have marg : ∀ i (B : Set α), P (X i ⁻¹' B) = ν B := by
    intro i B
    have := full (i + 1) (fun j => if j = i then B else Set.univ)
    have e1 : {ω | ∀ j < i + 1, X j ω ∈ (if j = i then B else Set.univ)} = X i ⁻¹' B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hω; simpa using hω i (by omega)
      · intro hω j _; by_cases hj : j = i
        · subst hj; simpa using hω
        · simp [hj]
    rw [e1] at this
    rw [this, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; simp at hi
  refine ⟨?_, fun i => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let n := S.sup id + 1
    have hS : ∀ i ∈ S, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have e1 : (⋂ i ∈ S, X i ⁻¹' sets i) =
        {ω | ∀ i < n, X i ω ∈ (if i ∈ S then sets i else Set.univ)} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hω i _; by_cases hi : i ∈ S
        · simpa [hi] using hω i hi
        · simp [hi]
      · intro hω i hi; simpa [hi] using hω i (hS i hi)
    rw [e1, full, ← Finset.prod_subset (s₁ := S) (fun i hi => Finset.mem_range.2 (hS i hi))]
    · exact Finset.prod_congr rfl (fun i hi => by simp [hi, marg])
    · intro i _ hi; simp [hi]
  · ext B _
    rw [Measure.map_apply (hX i) (hmeasA B), marg]


/-- `T` is nondecreasing for every integer path (in `ℕ ∪ {∞}`). -/
theorem sourceJumpTime_le_succ (b : ℕ → ℕ) (m : ℕ) : sourceJumpTime b m ≤ sourceJumpTime b (m + 1) := by
  by_cases htop : sourceJumpTime b m = ⊤
  · rw [sourceJumpTime_succ_top b m htop, htop]
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
    rw [sourceJumpTime_succ_coe b m t ht.symm, ← ht]
    apply le_sInf
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr hk.1.le

/-- `T_n = E_1 + ⋯ + E_n`, pathwise, in `ℕ ∪ {∞}`. -/
theorem sourceJumpTime_eq_sum_interJump (b : ℕ → ℕ) (n : ℕ) :
    sourceJumpTime b n = ∑ i ∈ Finset.range n, sourceInterJump b (i + 1) := by
  induction n with
  | zero => simp [sourceJumpTime_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, sourceInterJump, Nat.add_sub_cancel,
      add_tsub_cancel_of_le (sourceJumpTime_le_succ b n)]

/-- The Bernoulli law `Bin(1,p) = p δ_1 + (1-p) δ_0`. -/
def sourceBernoulliLaw (p : ℝ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

theorem sourceBernoulliLaw_singleton (p : ℝ) (v : ℕ) :
    sourceBernoulliLaw p {v} =
      if v = 1 then ENNReal.ofReal p else if v = 0 then ENNReal.ofReal (1 - p) else 0 := by
  simp only [sourceBernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton v)]
  rcases Nat.lt_trichotomy v 1 with h | h | h
  · have : v = 0 := by omega
    subst this; simp
  · subst h; simp
  · have h1 : (1 : ℕ) ∉ ({v} : Set ℕ) := by simp; omega
    have h0 : (0 : ℕ) ∉ ({v} : Set ℕ) := by simp; omega
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h0, if_neg (by omega),
      if_neg (by omega)]
    simp


/-- `Geo_{ℕ*}(p) = ∑_{n ≥ 1} p (1-p)^{n-1} δ_n`. -/
def sourceGeometricLaw (p : ℝ) : Measure ℕ :=
  Measure.sum (fun n : ℕ =>
    (if 1 ≤ n then ENNReal.ofReal (p * (1 - p) ^ (n - 1)) else 0) • Measure.dirac n)

theorem sourceGeometricLaw_singleton (p : ℝ) (g : ℕ) :
    sourceGeometricLaw p {g} = if 1 ≤ g then ENNReal.ofReal (p * (1 - p) ^ (g - 1)) else 0 := by
  rw [sourceGeometricLaw, Measure.sum_apply _ (measurableSet_singleton g), tsum_eq_single g]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton g), smul_eq_mul, mul_one]
  · intro n hn
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton g),
      Set.indicator_of_notMem (by simpa using hn), smul_eq_mul, mul_zero]

theorem sourceGeometric_series (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, (if 1 ≤ n then ENNReal.ofReal (p * (1 - p) ^ (n - 1)) else 0) = 1 := by
  rw [tsum_eq_zero_add' (ENNReal.summable)]
  simp only [Nat.le_zero, one_ne_zero, ite_false, zero_add, le_add_iff_nonneg_left, zero_le,
    ite_true, Nat.add_sub_cancel]
  have h1 : 0 ≤ 1 - p := by linarith
  simp_rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1]
    congr 1; ring
  rw [this, ENNReal.mul_inv_cancel (by simpa using hp) ENNReal.ofReal_ne_top]

theorem sourceGeometricLaw_isProbability (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (sourceGeometricLaw p) := by
  constructor
  rw [sourceGeometricLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact sourceGeometric_series p hp hp1

/-- The mean of `Geo_{ℕ*}(p)` is `1/p`. -/
theorem sourceGeometricLaw_mean (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫⁻ n, (n : ℝ≥0∞) ∂(sourceGeometricLaw p) = ENNReal.ofReal (1 / p) := by
  rw [lintegral_countable']
  simp_rw [sourceGeometricLaw_singleton]
  have hterm : ∀ n : ℕ, (n : ℝ≥0∞) * (if 1 ≤ n then ENNReal.ofReal (p * (1 - p) ^ (n - 1)) else 0)
      = ENNReal.ofReal (n * p * (1 - p) ^ (n - 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [if_pos (show 1 ≤ n from h0), mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  simp_rw [hterm]
  have h1 : 0 ≤ 1 - p := by linarith
  have hr : ‖(1 - p : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h1]; linarith
  have hs : HasSum (fun n : ℕ => (n : ℝ) * p * (1 - p) ^ (n - 1)) (1 / p) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hA := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_norm_lt_one hr)
    have hB := hA.mul_left p
    convert hB using 1
    · ext n; ring
    · have hp' : p ≠ 0 := hp.ne'
      rw [show (1 : ℝ) - (1 - p) = p by ring]
      field_simp
      ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]

/-- `Geo_{ℕ*}(p)` seen in `ℕ ∪ {∞}` (the space of values of the inter-jump durations). -/
def sourceGeometricLawENat (p : ℝ) : Measure ℕ∞ :=
  (sourceGeometricLaw p).map (fun n : ℕ => (n : ℕ∞))

theorem sourceGeometricLawENat_coe (p : ℝ) (g : ℕ) :
    sourceGeometricLawENat p {(g : ℕ∞)} = sourceGeometricLaw p {g} := by
  rw [sourceGeometricLawENat, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  congr 1
  ext n; simp

theorem sourceGeometricLawENat_top (p : ℝ) : sourceGeometricLawENat p {⊤} = 0 := by
  rw [sourceGeometricLawENat, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have : (fun n : ℕ => (n : ℕ∞)) ⁻¹' {⊤} = ∅ := by ext n; simp
  rw [this, measure_empty]

theorem sourceGeometricLawENat_isProbability (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (sourceGeometricLawENat p) := by
  have := sourceGeometricLaw_isProbability p hp hp1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

/-- The source model: `(Y_n)_{n ≥ 1}` i.i.d. of law `Bin(1,p)` on a probability space. -/
structure SourceBernoulliModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) where
  Y : ℕ → Ω → ℕ
  measurable_Y : ∀ j, 1 ≤ j → Measurable (Y j)
  iIndep_Y : iIndepFun (fun j => Y (j + 1)) P
  law_Y : ∀ j, 1 ≤ j → P.map (Y j) = sourceBernoulliLaw p

namespace SourceBernoulliModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
  (M : SourceBernoulliModel P p)

/-- The Bernoulli process `B_0 = 0`, `B_n = Y_1 + ⋯ + Y_n`. -/
def B (n : ℕ) (ω : Ω) : ℕ := sourceBernoulliPath (fun j => M.Y j ω) n
/-- The jump times `T_n` (values in `ℕ ∪ {∞}`). -/
def T (m : ℕ) (ω : Ω) : ℕ∞ := sourceJumpTime (fun k => M.B k ω) m
/-- The inter-jump durations `E_n = T_n - T_{n-1}`. -/
def E (n : ℕ) (ω : Ω) : ℕ∞ := sourceInterJump (fun k => M.B k ω) n

theorem E_eq (n : ℕ) (ω : Ω) : M.E n ω = M.T n ω - M.T (n - 1) ω := rfl

theorem prob_Y_singleton (j : ℕ) (hj : 1 ≤ j) (v : ℕ) :
    P (M.Y j ⁻¹' {v}) = sourceBernoulliLaw p {v} := by
  rw [← M.law_Y j hj, Measure.map_apply (M.measurable_Y j hj) (measurableSet_singleton v)]

theorem ae_Y_le_one : ∀ᵐ ω ∂P, ∀ j, 1 ≤ j → M.Y j ω ≤ 1 := by
  rw [ae_all_iff]
  intro j
  by_cases hj : 1 ≤ j
  · rw [ae_iff]
    have hset : {ω | ¬ (1 ≤ j → M.Y j ω ≤ 1)} = M.Y j ⁻¹' {v | 1 < v} := by
      ext ω; simp [hj]
    rw [hset, ← Measure.map_apply (M.measurable_Y j hj) (DiscreteMeasurableSpace.forall_measurableSet _),
      M.law_Y j hj]
    simp only [sourceBernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
    simp [Set.indicator]
  · exact Filter.Eventually.of_forall (fun ω h => absurd h hj)

theorem ae_unitStep : ∀ᵐ ω ∂P, SourceUnitStepPath (fun k => M.B k ω) := by
  filter_upwards [M.ae_Y_le_one] with ω hω
  exact sourceBernoulliPath_unitStep _ hω

theorem measurable_B (n : ℕ) : Measurable (M.B n) := by
  unfold B sourceBernoulliPath
  exact Finset.measurable_sum _ (fun j hj => M.measurable_Y j (Finset.mem_Icc.mp hj).1)

theorem measurable_T (m : ℕ) : Measurable (M.T m) := by
  have hEq : ∀ s t, Measurable fun ω => M.B s ω = M.B t ω := fun s t =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (M.measurable_B s) (M.measurable_B t))
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hT : ∀ t : ℕ∞, Measurable fun ω => M.T m ω = t := fun t =>
      measurableSet_setOfPred.1 (ih (measurableSet_singleton t))
    apply measurable_to_countable'
    intro e
    induction e using ENat.recTopCoe with
    | top =>
      have : M.T (m + 1) ⁻¹' {⊤} = {ω | M.T m ω = ⊤ ∨ ∃ t : ℕ, M.T m ω = t ∧
          ∀ k, t < k → M.B k ω = M.B t ω} := by
        ext ω; exact sourceJumpTime_succ_eq_top_iff _ m
      rw [this]
      exact measurableSet_setOfPred.2 ((hT ⊤).or (Measurable.exists fun t => (hT t).and
        (Measurable.forall fun k => measurable_const.imp (hEq k t))))
    | coe s =>
      have : M.T (m + 1) ⁻¹' {(s : ℕ∞)} = {ω | ∃ t : ℕ, M.T m ω = t ∧ t < s ∧
          M.B s ω ≠ M.B t ω ∧ ∀ k, t < k → k < s → M.B k ω = M.B t ω} := by
        ext ω; exact sourceJumpTime_succ_eq_coe_iff _ m s
      rw [this]
      exact measurableSet_setOfPred.2 (Measurable.exists fun t => (hT t).and (measurable_const.and
        ((hEq s t).not.and (Measurable.forall fun k => measurable_const.imp
          (measurable_const.imp (hEq k t))))))

theorem measurable_E (n : ℕ) : Measurable (M.E n) :=
  (measurable_of_countable (fun q : ℕ∞ × ℕ∞ => q.1 - q.2)).comp
    ((M.measurable_T n).prodMk (M.measurable_T (n - 1)))

/-- Probability of a finite increment pattern. -/
theorem prob_pattern (ε : ℕ → ℕ) (N : ℕ) :
    P {ω | ∀ j < N, M.Y (j + 1) ω = ε j} =
      ∏ j ∈ Finset.range N, sourceBernoulliLaw p {ε j} := by
  have hset : {ω | ∀ j < N, M.Y (j + 1) ω = ε j} =
      ⋂ j ∈ Finset.range N, (fun j => M.Y (j + 1)) j ⁻¹' {ε j} := by
    ext ω; simp
  rw [hset, M.iIndep_Y.measure_inter_preimage_eq_mul (Finset.range N)
    (sets := fun j => {ε j}) (fun j _ => measurableSet_singleton _)]
  exact Finset.prod_congr rfl (fun j _ => M.prob_Y_singleton (j + 1) (by omega) _)

/-- Cylinder probability for prescribed jump times:
`P(T_1 = t_1, …, T_n = t_n, T_{n+1} > N) = p^n (1-p)^(N-n)` for `N ≥ t_n`. -/
theorem prob_jumpTimes_cylinder {t : ℕ → ℕ} (ht : StrictMono t) (ht0 : t 0 = 0) (n N : ℕ)
    (hN : t n ≤ N) :
    P {ω | (∀ i ≤ n, M.T i ω = t i) ∧ ¬ M.T (n + 1) ω ≤ N} =
      ENNReal.ofReal p ^ n * ENNReal.ofReal (1 - p) ^ (N - n) := by
  have hc := sourceJumpProfile_unitStep ht ht0 n
  have hcN : sourceJumpProfile t n N = n := by
    have h1 := sourceJumpProfile_at ht n n le_rfl
    have h2 := hc.mono hN
    have h3 := sourceJumpProfile_le t n N
    omega
  have hae : {ω | (∀ i ≤ n, M.T i ω = t i) ∧ ¬ M.T (n + 1) ω ≤ N} =ᵐ[P]
      {ω | ∀ j < N, M.Y (j + 1) ω =
        sourceJumpProfile t n (j + 1) - sourceJumpProfile t n j} := by
    filter_upwards [M.ae_unitStep] with ω hω
    exact propext ((sourceJumpTimes_eq_iff_profile hω ht ht0 n N hN).trans
      (sourceBernoulliPath_eq_profile_iff _ hc N))
  rw [measure_congr hae, M.prob_pattern (fun j => sourceJumpProfile t n (j + 1) - sourceJumpProfile t n j) N,
    sourceUnitStep_prod_weights hc (fun v => sourceBernoulliLaw p {v}), hcN,
    sourceBernoulliLaw_singleton, sourceBernoulliLaw_singleton]
  simp

/-- Runs of failures have geometric probability: `P(Y_{N+1} = ⋯ = Y_{N+M} = 0) = (1-p)^M`. -/
theorem prob_failure_block (N L : ℕ) :
    P {ω | ∀ j < L, M.Y (N + j + 1) ω = 0} = ENNReal.ofReal (1 - p) ^ L := by
  have hset : {ω | ∀ j < L, M.Y (N + j + 1) ω = 0} =
      ⋂ i ∈ Finset.Ico N (N + L), (fun j => M.Y (j + 1)) i ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h i hi
      have := h (i - N) (by omega)
      rwa [show N + (i - N) + 1 = i + 1 by omega] at this
    · intro h j hj
      exact h (N + j) ⟨by omega, by omega⟩
  rw [hset, M.iIndep_Y.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_congr rfl (fun i _ => M.prob_Y_singleton (i + 1) (by omega) 0)]
  simp [sourceBernoulliLaw_singleton]

/-- Almost surely there are infinitely many successes (`p > 0`). -/
theorem ae_infinitely_many_successes (hp : 0 < p) :
    ∀ᵐ ω ∂P, ∀ N, ∃ j, M.Y (N + j + 1) ω ≠ 0 := by
  rw [ae_all_iff]
  intro N
  rw [ae_iff]
  simp only [ne_eq, not_exists, not_not]
  apply le_antisymm _ (by simp)
  have hlt : ENNReal.ofReal (1 - p) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hlt)
  intro L
  rw [← M.prob_failure_block N L]
  exact measure_mono (fun ω hω j _ => hω j)

/-- Almost surely every jump time `T_m` is finite (`p > 0`). -/
theorem ae_T_finite (hp : 0 < p) : ∀ᵐ ω ∂P, ∀ m, M.T m ω ≠ ⊤ := by
  filter_upwards [M.ae_Y_le_one, M.ae_infinitely_many_successes hp] with ω hy hinf
  have hb := sourceBernoulliPath_unitStep _ hy
  have hunb : ∀ m, ∃ k, m ≤ M.B k ω := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨j, hj⟩ := hinf k
      refine ⟨k + j + 1, ?_⟩
      have h1 := hy (k + j + 1) (by omega)
      have h2 : M.B (k + j + 1) ω = M.B (k + j) ω + M.Y (k + j + 1) ω :=
        sourceBernoulliPath_succ _ _
      have h3 := hb.mono (show k ≤ k + j by omega)
      change M.B k ω ≤ M.B (k + j) ω at h3
      omega
  intro m
  obtain ⟨k, hk⟩ := hunb m
  have := (sourceJumpTime_le_iff hb m k).2 hk
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) this

/-- Almost surely all inter-jump durations take values in `ℕ* = {1,2,…}`. -/
theorem ae_E_pos_nat (hp : 0 < p) : ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → ∃ g : ℕ, 1 ≤ g ∧ M.E n ω = g := by
  filter_upwards [M.ae_unitStep, M.ae_T_finite hp] with ω hb hfin
  intro n hn
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (hfin (n - 1))
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (hfin n)
  have hlt := sourceJumpTime_lt_succ hb (n - 1) a ha.symm
  rw [show n - 1 + 1 = n by omega] at hlt
  change (a : ℕ∞) < M.T n ω at hlt
  rw [← hs] at hlt
  have : a < s := by exact_mod_cast hlt
  refine ⟨s - a, by omega, ?_⟩
  rw [E_eq, ← hs, ← ha]
  exact (ENat.natCast_sub s a).symm

/-- The joint law of the inter-jump durations: for `g_1,…,g_n ≥ 1`,
`P(E_1 = g_1, …, E_n = g_n) = ∏ p (1-p)^{g_i - 1}`. -/
theorem prob_gaps_eq (hp : 0 < p) (hp1 : p ≤ 1) (h : ℕ → ℕ) (hh : ∀ l, 1 ≤ h l) (n : ℕ) :
    P {ω | ∀ i < n, M.E (i + 1) ω = h i} =
      ∏ i ∈ Finset.range n, sourceGeometricLaw p {h i} := by
  let t : ℕ → ℕ := fun i => ∑ l ∈ Finset.range i, h l
  have ht : StrictMono t := strictMono_nat_of_lt_succ (fun i => by
    simp only [t, Finset.sum_range_succ]; have := hh i; omega)
  have ht0 : t 0 = 0 := by simp [t]
  have htsucc : ∀ i, t (i + 1) = t i + h i := fun i => Finset.sum_range_succ _ _
  have hae : {ω | ∀ i < n, M.E (i + 1) ω = h i} =ᵐ[P]
      {ω | (∀ i ≤ n, M.T i ω = t i) ∧ ¬ M.T (n + 1) ω ≤ (t n : ℕ)} := by
    filter_upwards [M.ae_unitStep] with ω hb
    apply propext
    constructor
    · intro hE
      have hT : ∀ i ≤ n, M.T i ω = t i := by
        intro i hi
        induction i with
        | zero => rw [ht0]; rfl
        | succ i ih =>
          have h1 := hE i (by omega)
          rw [E_eq, Nat.add_sub_cancel, ih (by omega)] at h1
          by_cases htop : M.T (i + 1) ω = ⊤
          · rw [htop] at h1; simp at h1
          · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
            rw [← hs] at h1 ⊢
            have hmono := sourceJumpTime_mono hb (Nat.le_succ i)
            change M.T i ω ≤ M.T (i + 1) ω at hmono
            rw [ih (by omega), ← hs] at hmono
            have hle : t i ≤ s := by exact_mod_cast hmono
            rw [← ENat.natCast_sub] at h1
            have h2 : s - t i = h i := by exact_mod_cast h1
            rw [htsucc]
            congr 1
            omega
      exact ⟨hT, fun hle => by
        have := sourceJumpTime_lt_succ hb n (t n) (hT n le_rfl)
        exact absurd hle (not_le.2 this)⟩
    · rintro ⟨hT, _⟩ i hi
      rw [E_eq, Nat.add_sub_cancel, hT i (by omega), hT (i + 1) (by omega), ← ENat.natCast_sub,
        htsucc]
      congr 1
      omega
  rw [measure_congr hae, M.prob_jumpTimes_cylinder ht ht0 n (t n) le_rfl]
  simp_rw [sourceGeometricLaw_singleton, if_pos (hh _)]
  have hsum : ∀ m, ∑ i ∈ Finset.range m, (h i - 1) = t m - m := by
    intro m
    induction m with
    | zero => simp [ht0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, htsucc]
      have h2 : m ≤ t m := ht.id_le m
      have h3 := hh m
      omega
  have h1 : 0 ≤ 1 - p := by linarith
  simp_rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    hsum]

/-- The inter-jump durations `(E_n)_{n ≥ 1}` are i.i.d. of law `Geo_{ℕ*}(p)`. -/
theorem gaps_iid [IsProbabilityMeasure P] (hp : 0 < p) (hp1 : p ≤ 1) :
    iIndepFun (fun i => M.E (i + 1)) P ∧ ∀ n, 1 ≤ n → P.map (M.E n) = sourceGeometricLawENat p := by
  have := sourceGeometricLawENat_isProbability p hp hp1
  have key := sourceIIndepFun_of_jointPointMass (fun i => M.E (i + 1))
    (fun i => M.measurable_E (i + 1)) (sourceGeometricLawENat p) (fun n g => by
      classical
      by_cases hall : ∀ i < n, ∃ h : ℕ, 1 ≤ h ∧ g i = h
      · let hh : ℕ → ℕ := fun l => if hl : l < n then Classical.choose (hall l hl) else 1
        have hh1 : ∀ l, 1 ≤ hh l := by
          intro l; simp only [hh]; split_ifs with hl
          · exact (Classical.choose_spec (hall l hl)).1
          · exact le_rfl
        have hg : ∀ i < n, g i = hh i := by
          intro i hi; simp only [hh, dif_pos hi]
          exact (Classical.choose_spec (hall i hi)).2
        have e1 : {ω | ∀ i < n, M.E (i + 1) ω = g i} = {ω | ∀ i < n, M.E (i + 1) ω = hh i} := by
          ext ω; simp only [Set.mem_ofPred_eq]
          exact forall₂_congr (fun i hi => by rw [hg i hi])
        rw [e1, M.prob_gaps_eq hp hp1 hh hh1 n]
        exact Finset.prod_congr rfl (fun i hi => by
          rw [hg i (Finset.mem_range.1 hi), sourceGeometricLawENat_coe])
      · push Not at hall
        obtain ⟨i, hi, hgi⟩ := hall
        have hz : sourceGeometricLawENat p {g i} = 0 := by
          induction hge : g i using ENat.recTopCoe with
          | top => exact sourceGeometricLawENat_top p
          | coe a =>
            rw [sourceGeometricLawENat_coe, sourceGeometricLaw_singleton]
            have : ¬ 1 ≤ a := fun ha => hgi a ha hge
            simp [this]
        rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) hz]
        have hnull : P {ω | M.E (i + 1) ω = g i} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [M.ae_E_pos_nat hp] with ω hω
          obtain ⟨a, ha, hae⟩ := hω (i + 1) (by omega)
          intro hmem
          exact hgi a ha ((show M.E (i + 1) ω = g i from hmem).symm.trans hae)
        exact measure_mono_null (fun ω (hω : ω ∈ {ω | ∀ i < n, M.E (i + 1) ω = g i}) =>
          (show M.E (i + 1) ω = g i from hω i hi)) hnull)
  refine ⟨key.1, fun n hn => ?_⟩
  have := key.2 (n - 1)
  rwa [show n - 1 + 1 = n by omega] at this

/-- Mean of the inter-jump durations: `𝔼[E_n] = 1/p` (as a Lebesgue integral, hence no junk). -/
theorem mean_E [IsProbabilityMeasure P] (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ ω, ((M.E n ω : ℕ∞) : ℝ≥0∞) ∂P = ENNReal.ofReal (1 / p) := by
  rw [← lintegral_map (f := fun e : ℕ∞ => (e : ℝ≥0∞)) (measurable_of_countable _)
    (M.measurable_E n), (M.gaps_iid hp hp1).2 n hn, sourceGeometricLawENat,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  simp only [ENat.toENNReal_coe]
  exact sourceGeometricLaw_mean p hp hp1

end SourceBernoulliModel

/-! ## Source endpoints (`ch-poisson.tex`, lines 38–61) -/

theorem sourceBernoulliLaw_isProbability (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (sourceBernoulliLaw p) := by
  constructor
  simp only [sourceBernoulliLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

/-- Non-vacuity: for every `p ∈ (0,1]` the model exists (canonical product space). -/
def sourceCanonicalBernoulliModel (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    @SourceBernoulliModel (ℕ → ℕ) MeasurableSpace.pi
      (haveI := sourceBernoulliLaw_isProbability p hp.le hp1
       Measure.infinitePi (fun _ : ℕ => sourceBernoulliLaw p)) p :=
  haveI := sourceBernoulliLaw_isProbability p hp.le hp1
  { Y := fun j ω => ω (j - 1)
    measurable_Y := fun j _ => measurable_pi_apply (j - 1)
    iIndep_Y := by
      have := iIndepFun_infinitePi (P := fun _ : ℕ => sourceBernoulliLaw p)
        (X := fun _ : ℕ => (id : ℕ → ℕ)) (fun _ => measurable_id)
      exact this
    law_Y := fun j _ => Measure.infinitePi_map_eval _ (j - 1) }

/-- Lines 38–43: the Bernoulli process `B_0 = 0`, `B_n = Y_1 + ⋯ + Y_n` built on i.i.d.
`Bin(1,p) = pδ_1 + (1-p)δ_0` variables; it starts at `0`, `B_{n+1} = B_n + Y_{n+1}`,
`P(Y_n = 1) = p`, `P(Y_n = 0) = 1-p`, and almost surely its increments lie in `{0,1}`. -/
theorem source_bernoulli_process_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (M : SourceBernoulliModel P p) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ ω, M.B 0 ω = 0) ∧ (∀ n ω, M.B n ω = ∑ j ∈ Finset.Icc 1 n, M.Y j ω) ∧
    (∀ n ω, M.B (n + 1) ω = M.B n ω + M.Y (n + 1) ω) ∧
    (∀ j, 1 ≤ j → P (M.Y j ⁻¹' {1}) = ENNReal.ofReal p ∧
      P (M.Y j ⁻¹' {0}) = ENNReal.ofReal (1 - p)) ∧
    (∀ᵐ ω ∂P, ∀ n, M.B (n + 1) ω = M.B n ω ∨ M.B (n + 1) ω = M.B n ω + 1) ∧
    Nonempty (@SourceBernoulliModel (ℕ → ℕ) MeasurableSpace.pi
      (haveI := sourceBernoulliLaw_isProbability p hp.le hp1
       Measure.infinitePi (fun _ : ℕ => sourceBernoulliLaw p)) p) := by
  refine ⟨fun ω => sourceBernoulliPath_zero _, fun n ω => rfl,
    fun n ω => sourceBernoulliPath_succ _ n, fun j hj => ?_, ?_,
    ⟨sourceCanonicalBernoulliModel p hp hp1⟩⟩
  · rw [M.prob_Y_singleton j hj, M.prob_Y_singleton j hj, sourceBernoulliLaw_singleton,
      sourceBernoulliLaw_singleton]
    simp
  · filter_upwards [M.ae_unitStep] with ω hω n
    have := hω.2 n
    change M.B n ω ≤ M.B (n + 1) ω ∧ M.B (n + 1) ω ≤ M.B n ω + 1 at this
    omega

/-- Lines 44–46 (definition of the jump times): `T_0 = 0`,
`T_{n+1} = inf {k > T_n : B_k ≠ B_{T_n}}` (with `inf ∅ = ∞`); almost surely all `T_n` are
finite and strictly increasing; each `T_n` is a random variable. -/
theorem source_bernoulli_jump_times {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (M : SourceBernoulliModel P p) (hp : 0 < p) :
    (∀ ω, M.T 0 ω = 0) ∧
    (∀ n ω (t : ℕ), M.T n ω = t → M.T (n + 1) ω =
      sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | t < k ∧ M.B k ω ≠ M.B t ω})) ∧
    (∀ n ω, M.T n ω = ⊤ → M.T (n + 1) ω = ⊤) ∧
    (∀ n, Measurable (M.T n)) ∧
    (∀ᵐ ω ∂P, ∀ n, M.T n ω ≠ ⊤ ∧ M.T n ω < M.T (n + 1) ω) := by
  refine ⟨fun ω => rfl, fun n ω t ht => sourceJumpTime_succ_coe _ n t ht,
    fun n ω ht => sourceJumpTime_succ_top _ n ht, M.measurable_T, ?_⟩
  filter_upwards [M.ae_unitStep, M.ae_T_finite hp] with ω hb hfin n
  refine ⟨hfin n, ?_⟩
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (hfin n)
  rw [← ht]
  exact sourceJumpTime_lt_succ hb n t ht.symm

/-- Line 47: for `n ≥ 1`, `T_n` is the time of the `n`-th success: almost surely, for every
`t`, `T_n = t` iff `Y_t = 1` (a success at time `t ≥ 1`) and exactly `n` successes occurred
among `Y_1,…,Y_t`. -/
theorem source_bernoulli_jump_time_nth_success {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (M : SourceBernoulliModel P p) :
    ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → ∀ t : ℕ, M.T n ω = t ↔
      1 ≤ t ∧ M.Y t ω = 1 ∧ ((Finset.Icc 1 t).filter (fun j => M.Y j ω = 1)).card = n := by
  filter_upwards [M.ae_Y_le_one] with ω hy n hn t
  have hcount : ∀ s, M.B s ω = ((Finset.Icc 1 s).filter (fun j => M.Y j ω = 1)).card := by
    intro s
    rw [Finset.card_filter]
    unfold SourceBernoulliModel.B sourceBernoulliPath
    apply Finset.sum_congr rfl
    intro j hj
    have := hy j (Finset.mem_Icc.1 hj).1
    split_ifs with h
    · exact h
    · show M.Y j ω = 0
      omega
  rw [← hcount]
  exact sourceJumpTime_eq_iff_success hy n t hn

/-- Lines 48–53: the inter-jump durations `(E_n = T_n - T_{n-1})_{n ≥ 1}` are i.i.d. of law
`Geo_{ℕ*}(p) = ∑_{n ≥ 1} p (1-p)^{n-1} δ_n`, which has mean `1/p`; almost surely they take
values in `ℕ*`, and `𝔼[E_n] = 1/p`. -/
theorem source_bernoulli_gaps_iid_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (M : SourceBernoulliModel P p) (hp : 0 < p) (hp1 : p ≤ 1) :
    iIndepFun (fun i => M.E (i + 1)) P ∧
    (∀ n, 1 ≤ n → P.map (M.E n) = (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞))) ∧
    (∀ g : ℕ, sourceGeometricLaw p {g} =
      if 1 ≤ g then ENNReal.ofReal (p * (1 - p) ^ (g - 1)) else 0) ∧
    IsProbabilityMeasure (sourceGeometricLaw p) ∧
    ∫⁻ g, (g : ℝ≥0∞) ∂(sourceGeometricLaw p) = ENNReal.ofReal (1 / p) ∧
    (∀ᵐ ω ∂P, ∀ n, 1 ≤ n → ∃ g : ℕ, 1 ≤ g ∧ M.E n ω = g) ∧
    (∀ n, 1 ≤ n → ∫⁻ ω, ((M.E n ω : ℕ∞) : ℝ≥0∞) ∂P = ENNReal.ofReal (1 / p)) :=
  ⟨(M.gaps_iid hp hp1).1, (M.gaps_iid hp hp1).2, sourceGeometricLaw_singleton p,
    sourceGeometricLaw_isProbability p hp hp1, sourceGeometricLaw_mean p hp hp1,
    M.ae_E_pos_nat hp, fun n hn => M.mean_E hp hp1 n hn⟩

/-- Lines 54–59: `T_n = E_1 + ⋯ + E_n` (everywhere, in `ℕ ∪ {∞}`) and, almost surely,
`B_n = ∑_{m ≥ 1} 1_{T_m ≤ n}`; equivalently `B_k = m ↔ T_m ≤ k < T_{m+1}`. -/
theorem source_bernoulli_clock_and_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (M : SourceBernoulliModel P p) :
    (∀ n ω, M.T n ω = ∑ i ∈ Finset.range n, M.E (i + 1) ω) ∧
    (∀ᵐ ω ∂P, ∀ n, ((M.B n ω : ℕ) : ℝ≥0∞) =
      ∑' m : ℕ, (if M.T (m + 1) ω ≤ n then (1 : ℝ≥0∞) else 0)) ∧
    (∀ᵐ ω ∂P, ∀ k m : ℕ, M.B k ω = m ↔ M.T m ω ≤ k ∧ (k : ℕ∞) < M.T (m + 1) ω) := by
  refine ⟨fun n ω => sourceJumpTime_eq_sum_interJump _ n, ?_, ?_⟩
  · filter_upwards [M.ae_unitStep] with ω hb n
    exact sourcePath_eq_tsum_indicator hb n
  · filter_upwards [M.ae_unitStep] with ω hb k m
    exact sourcePath_eq_iff_jumpTime hb k m

/-- Lines 38–64 / 60–61 (atomic refinements): `B` is the counting process of tops separated by
i.i.d. geometric durations: the gaps are i.i.d. `Geo_{ℕ*}(p)` with mean `1/p`, their partial
sums are the success times, and `B_n` counts the tops `T_m ≤ n`, `m ≥ 1`. -/
theorem source_bernoulli_counting_process_of_geometric_gaps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (M : SourceBernoulliModel P p)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    iIndepFun (fun i => M.E (i + 1)) P ∧
    (∀ n, 1 ≤ n → P.map (M.E n) = (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞))) ∧
    (∀ n, 1 ≤ n → ∫⁻ ω, ((M.E n ω : ℕ∞) : ℝ≥0∞) ∂P = ENNReal.ofReal (1 / p)) ∧
    (∀ n ω, M.T n ω = ∑ i ∈ Finset.range n, M.E (i + 1) ω) ∧
    (∀ᵐ ω ∂P, ∀ n, 1 ≤ n → ∀ t : ℕ, M.T n ω = t ↔
      1 ≤ t ∧ M.Y t ω = 1 ∧ ((Finset.Icc 1 t).filter (fun j => M.Y j ω = 1)).card = n) ∧
    (∀ᵐ ω ∂P, ∀ n, ((M.B n ω : ℕ) : ℝ≥0∞) =
      ∑' m : ℕ, (if M.T (m + 1) ω ≤ n then (1 : ℝ≥0∞) else 0)) :=
  ⟨(M.gaps_iid hp hp1).1, (M.gaps_iid hp hp1).2, fun n hn => M.mean_E hp hp1 n hn,
    (source_bernoulli_clock_and_count M).1, source_bernoulli_jump_time_nth_success M,
    (source_bernoulli_clock_and_count M).2.1⟩

end ProSto.Poisson
