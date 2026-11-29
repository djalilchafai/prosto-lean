import ProSto.Martingales.UpcrossingChainCountBridge

/-!
# Convergence prevents infinitely many source upcrossings

Source: the forward implication in the proof of mondes, lines 2105–2112.
This file formalizes the first-passage facts needed to turn an eventual
no-upcrossing condition into a finite N∞. It is a prerequisite for, not yet the
full proof of, the source implication from convergence in EReal.
-/

open Filter
open scoped Topology

namespace ProSto.Martingales

/-- A finite recursive step is represented by its low hit followed by its
high hit. -/
theorem upcrossingStateFrom_succ_spec
    (x : ℕ → ℝ) (a b : ℝ) (start n r t : ℕ)
    (hprev : (upcrossingStateFrom x a b start n).2 = some r)
    (hnext : (upcrossingStateFrom x a b start (n + 1)).2 = some t) :
    ∃ s, firstIndexAfter (fun j => x j ≤ a) r = some s ∧
      firstIndexAfter (fun j => b ≤ x j) s = some t := by
  change (upcrossingStep x a b (upcrossingStateFrom x a b start n)).2 = some t at hnext
  simp only [upcrossingStep, hprev] at hnext
  cases hs : firstIndexAfter (fun j => x j ≤ a) r with
  | none => simp [hs] at hnext
  | some s =>
      refine ⟨s, rfl, ?_⟩
      simpa [hs] using hnext

/-- Completed source crossing times strictly increase by at least one index
at every step. The strictness uses a<b, so a single index cannot be both the
low and high hit. -/
theorem upcrossingStateFrom_time_lower_bound
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    ∀ n start t, (upcrossingStateFrom x a b start n).2 = some t →
      start + n ≤ t := by
  intro n
  induction n with
  | zero =>
      intro start t h
      change some start = some t at h
      have : start = t := Option.some.inj h
      omega
  | succ n ih =>
      intro start t h
      obtain ⟨r, hr⟩ := upcrossingStateFrom_prev_finite x a b start n h
      have hlowhigh :=
        upcrossingStateFrom_succ_spec x a b start n r t hr h
      obtain ⟨s, hs, ht⟩ := hlowhigh
      have hsProp := firstIndexAfter_spec hs
      have htProp := firstIndexAfter_spec ht
      have hst : s < t := by
        have hle := hsProp.1.trans htProp.1
        by_contra hnot
        have heq : s = t := by omega
        subst t
        exact (not_le_of_gt hab) (le_trans htProp.2 hsProp.2)
      have hrBound := ih start r hr
      omega

/-- If no low-high pair of visits occurs after index N, only finitely many
recursive high-passage indices can be completed. -/
theorem upcrossingCompletionIndices_finite_of_no_tail_pair
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (N : ℕ)
    (hNoPair : ∀ i j, N ≤ i → i < j →
      ¬ (x i ≤ a ∧ b ≤ x j)) :
    (upcrossingCompletionIndices x a b).Finite := by
  classical
  apply Set.Finite.subset (s := Finset.range (N + 2))
  · exact Finset.finite_toSet _
  · intro k hk
    by_contra hnot
    have hkLarge : N + 1 ≤ k := by
      by_contra h
      have : k < N + 1 := by omega
      exact hnot (Finset.mem_range.mpr (by omega))
    obtain ⟨t, ht⟩ := hk
    have hStage : (upcrossingFirstPassageState x a b (k + 1)).2 = some t := by
      simpa [upcrossingCompletionIndices] using ht
    have hStageN2 : ∃ u, (upcrossingFirstPassageState x a b (N + 2)).2 = some u := by
      obtain ⟨u, hu⟩ := upcrossingStateFrom_earlier_finite
        x a b 0 (N + 2) (k + 1) (by omega) t
        (by simpa [upcrossingStateFrom_zero_eq_source] using hStage)
      exact ⟨u, by simpa [upcrossingStateFrom_zero_eq_source] using hu⟩
    obtain ⟨u, huSource⟩ := hStageN2
    have hu : (upcrossingStateFrom x a b 0 (N + 2)).2 = some u := by
      simpa [upcrossingStateFrom_zero_eq_source] using huSource
    obtain ⟨r, hr⟩ := upcrossingStateFrom_earlier_finite
      x a b 0 (N + 1) (N + 2) (by omega) u hu
    have hrBound := upcrossingStateFrom_time_lower_bound x hab (N + 1) 0 r hr
    have hNextSpec := upcrossingStateFrom_succ_spec x a b 0 (N + 1) r u hr hu
    obtain ⟨s, hs, hhigh⟩ := hNextSpec
    have hsProp := firstIndexAfter_spec hs
    have hhighProp := firstIndexAfter_spec hhigh
    have hNsi : N ≤ s := by omega
    have hslt : s < u := by
      have hle := hsProp.1.trans hhighProp.1
      by_contra hnot
      have heq : s = u := by omega
      subst u
      exact (not_le_of_gt hab) (le_trans hhighProp.2 hsProp.2)
    exact hNoPair s u hNsi hslt ⟨hsProp.2, hhighProp.2⟩


/-- Convergence to a finite real value gives an eventual interval of diameter
strictly smaller than b-a, so no tail low-high pair can cross [a,b]. -/
theorem no_tail_pair_of_tendsto_real
    (x : ℕ → ℝ) {a b l : ℝ} (hab : a < b)
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 (l : EReal))) :
    ∃ N, ∀ i j, N ≤ i → i < j → ¬ (x i ≤ a ∧ b ≤ x j) := by
  let ε : ℝ := (b - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmem : (l : EReal) ∈ Set.Ioo ((l - ε : ℝ) : EReal)
      ((l + ε : ℝ) : EReal) := by
    constructor
    · exact EReal.coe_lt_coe_iff.mpr (sub_lt_self l hε)
    · exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right l hε)
  have hIoo : Set.Ioo ((l - ε : ℝ) : EReal) ((l + ε : ℝ) : EReal) ∈
      𝓝 (l : EReal) :=
    isOpen_Ioo.mem_nhds hmem
  have hEvent : ∀ᶠ n : ℕ in atTop,
      ((l - ε : ℝ) : EReal) < (x n : EReal) ∧
        (x n : EReal) < ((l + ε : ℝ) : EReal) := by
    filter_upwards [hlim.eventually hIoo] with n hn
    exact hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvent
  refine ⟨N, ?_⟩
  intro i j hNi hij hPair
  have hlow := (EReal.coe_lt_coe_iff.mp (hN i hNi).1)
  have hhigh := (EReal.coe_lt_coe_iff.mp
    (hN j (le_trans hNi (le_of_lt hij))).2)
  have hgap : 2 * ε < b - a := by dsimp [ε]; linarith
  rcases hPair with ⟨hxi, hxj⟩
  linarith

/-- Convergence to +∞ eventually places every term above b, so no tail
upcrossing can start with a low visit. -/
theorem no_tail_pair_of_tendsto_top
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b)
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 (⊤ : EReal))) :
    ∃ N, ∀ i j, N ≤ i → i < j → ¬ (x i ≤ a ∧ b ≤ x j) := by
  have hmem : Set.Ioi (b : EReal) ∈ 𝓝 (⊤ : EReal) := by
    exact isOpen_Ioi.mem_nhds (EReal.coe_lt_top b)
  have hEvent : ∀ᶠ n : ℕ in atTop, (b : EReal) < (x n : EReal) := by
    filter_upwards [hlim.eventually hmem] with n hn
    exact hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvent
  refine ⟨N, ?_⟩
  intro i _ hNi _ hPair
  rcases hPair with ⟨hxi, _⟩
  have hbi : b < x i := EReal.coe_lt_coe_iff.mp (hN i hNi)
  linarith

/-- Convergence to -∞ eventually places every term below a, so no tail
upcrossing can finish with a high visit. -/
theorem no_tail_pair_of_tendsto_bot
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b)
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 (⊥ : EReal))) :
    ∃ N, ∀ i j, N ≤ i → i < j → ¬ (x i ≤ a ∧ b ≤ x j) := by
  have hmem : Set.Iio (a : EReal) ∈ 𝓝 (⊥ : EReal) := by
    exact isOpen_Iio.mem_nhds (EReal.bot_lt_coe a)
  have hEvent : ∀ᶠ n : ℕ in atTop, (x n : EReal) < (a : EReal) := by
    filter_upwards [hlim.eventually hmem] with n hn
    exact hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvent
  refine ⟨N, ?_⟩
  intro i j hNi hij hPair
  rcases hPair with ⟨_, hxj⟩
  have hja : x j < a := EReal.coe_lt_coe_iff.mp (hN j (le_trans hNi (le_of_lt hij)))
  linarith

/-- Any limit in the extended real line supplies a tail with no low-high pair.
The three cases are kept explicit as in the source proof. -/
theorem exists_no_tail_pair_of_tendsto_ereal
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) {l : EReal}
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    ∃ N, ∀ i j, N ≤ i → i < j → ¬ (x i ≤ a ∧ b ≤ x j) := by
  cases l using EReal.rec with
  | bot => exact no_tail_pair_of_tendsto_bot x hab hlim
  | coe r => exact no_tail_pair_of_tendsto_real x hab hlim
  | top => exact no_tail_pair_of_tendsto_top x hab hlim

/-- The source's forward implication: convergence in Rbar leaves only finitely
many completed first-passage crossings, hence N∞<∞. -/
theorem sourceUpcrossingCount_lt_top_of_tendsto
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) {l : EReal}
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    sourceUpcrossingCount x a b < ⊤ := by
  obtain ⟨N, hNoPair⟩ := exists_no_tail_pair_of_tendsto_ereal x hab hlim
  exact (sourceUpcrossingCount_lt_top_iff_finite x a b).2
    (upcrossingCompletionIndices_finite_of_no_tail_pair x hab N hNoPair)

end ProSto.Martingales
