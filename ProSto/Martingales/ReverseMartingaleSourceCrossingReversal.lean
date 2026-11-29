import ProSto.Martingales.UpcrossingSourceFiniteCount

/-! Finite-horizon reversal of the actual source upcrossing count. The proof
uses bounded ordered low/high visits and their greedy-first-passage equivalence;
no crossing-count comparison is an input. -/
open MeasureTheory
namespace ProSto.Martingales

def SourceBoundedCrossingChain (x : ℕ → ℝ) (a b : ℝ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, lo, hi => ∃ s t, lo ≤ s ∧ s < t ∧ t ≤ hi ∧ x s ≤ a ∧ b ≤ x t ∧
      SourceBoundedCrossingChain x a b n (t+1) hi

theorem sourceBoundedChain_mono_start (x : ℕ → ℝ) (a b : ℝ) (n lo lo' hi : ℕ)
    (hle : lo ≤ lo') (h : SourceBoundedCrossingChain x a b n lo' hi) :
    SourceBoundedCrossingChain x a b n lo hi := by
  cases n with
  | zero => trivial
  | succ n => obtain ⟨s,t,hs,hst,hthi,hsa,hbt,htail⟩ := h
              exact ⟨s,t,hle.trans hs,hst,hthi,hsa,hbt,htail⟩

theorem sourceBoundedChain_shift_high (x : ℕ → ℝ) {a b : ℝ} (hab : a<b)
    (n lo hi : ℕ) (hhigh : b ≤ x lo)
    (h : SourceBoundedCrossingChain x a b n lo hi) :
    SourceBoundedCrossingChain x a b n (lo+1) hi := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨s,t,hs,hst,hthi,hsa,hbt,htail⟩ := h
    have hne : s ≠ lo := by intro he; rw [he] at hsa; linarith
    exact ⟨s,t,by omega,hst,hthi,hsa,hbt,htail⟩

theorem sourceBoundedChain_iff_completion (x : ℕ → ℝ) {a b : ℝ} (hab : a<b)
    (n lo hi : ℕ) (hlohi : lo ≤ hi) : SourceBoundedCrossingChain x a b n lo hi ↔
      ∃ t, (upcrossingStateFrom x a b lo n).2=some t ∧ t ≤ hi := by
  induction n generalizing lo with
  | zero => simp [SourceBoundedCrossingChain, upcrossingStateFrom, hlohi]
  | succ n ih =>
    constructor
    · rintro ⟨s,j,hlo,hsj,hjhi,hsa,hbj,htail⟩
      obtain ⟨s',hs'⟩ := firstIndexAfter_exists_of_hit (p := fun j => x j ≤ a) hlo hsa
      have hsmin := firstIndexAfter_min hs' hlo hsa
      obtain ⟨t,ht⟩ := firstIndexAfter_exists_of_hit (p := fun j => b ≤ x j) (hsmin.trans hsj.le) hbj
      have htmin := firstIndexAfter_min ht (hsmin.trans hsj.le) hbj
      have hfirst : (upcrossingStateFrom x a b lo 1).2=some t := by
        change (upcrossingStep x a b (none,some lo)).2=some t
        simp [upcrossingStep, hs', ht]
      have htail' := sourceBoundedChain_mono_start x a b n t (j+1) hi (by omega) htail
      obtain ⟨u,hu,huhi⟩ := (ih t (htmin.trans hjhi)).mp htail'
      exact ⟨u,(upcrossingStateFrom_tail_high x a b lo t hfirst n).trans hu,huhi⟩
    · rintro ⟨t,ht,hthi⟩
      obtain ⟨t₀,hfirst⟩ := upcrossingStateFrom_earlier_finite x a b lo 1 (n+1) (by omega) t ht
      obtain ⟨s,hs,ht₀,hlo,hsa,hbt,hst⟩ := upcrossingStateFrom_one_spec x a b hab lo t₀ hfirst
      have htailstate : (upcrossingStateFrom x a b t₀ n).2=some t :=
        (upcrossingStateFrom_tail_high x a b lo t₀ hfirst n).symm.trans ht
      have htime := upcrossingStateFrom_time_lower_bound x hab n t₀ t htailstate
      have htail := (ih t₀ (by omega)).mpr ⟨t,htailstate,hthi⟩
      exact ⟨s,t₀,hlo,hst,by omega,hsa,hbt,
        sourceBoundedChain_shift_high x hab n t₀ hi hbt htail⟩

theorem sourceBoundedChain_snoc (x : ℕ → ℝ) (a b : ℝ) (n lo cap hi u v : ℕ)
    (h : SourceBoundedCrossingChain x a b n lo cap)
    (hlo : lo ≤ u) (hcap : cap < u) (huv : u<v) (hv : v≤hi)
    (hua : x u ≤ a) (hbv : b ≤ x v) :
    SourceBoundedCrossingChain x a b (n+1) lo hi := by
  induction n generalizing lo with
  | zero => exact ⟨u,v,hlo,huv,hv,hua,hbv,True.intro⟩
  | succ n ih =>
    obtain ⟨s,t,hs,hst,htcap,hsa,hbt,htail⟩ := h
    exact ⟨s,t,hs,hst,by omega,hsa,hbt,
      ih (t+1) htail (by omega)⟩

theorem sourceBoundedChain_reverse (x : ℕ → ℝ) {a b : ℝ} (_hab : a<b)
    (K n lo hi : ℕ) (hhi : hi ≤ K)
    (h : SourceBoundedCrossingChain x a b n lo hi) :
    SourceBoundedCrossingChain (fun k => -x (K-k)) (-b) (-a) n (K-hi) (K-lo) := by
  induction n generalizing lo hi with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,t,hs,hst,ht,hsa,hbt,htail⟩ := h
    have hr := ih (t+1) hi hhi htail
    have hlow : K-hi ≤ K-t := Nat.sub_le_sub_left ht K
    have hbackS : K-(K-s)=s := Nat.sub_sub_self (by omega)
    have hbackT : K-(K-t)=t := Nat.sub_sub_self (by omega)
    cases n with
    | zero =>
      exact ⟨K-t,K-s,hlow,by omega,by omega,by dsimp; rw [hbackT]; linarith,
        by dsimp; rw [hbackS]; linarith,True.intro⟩
    | succ m =>
      obtain ⟨u,v,hu,huv,hv,_,_,_⟩ := htail
      apply sourceBoundedChain_snoc (fun k => -x (K-k)) (-b) (-a) (m+1)
        (K-hi) (K-(t+1)) (K-lo) (K-t) (K-s) hr hlow
      · omega
      · omega
      · omega
      · rw [hbackT]; linarith
      · rw [hbackS]; linarith

theorem sourceUpcrossingsAt_le_iff_bounded_chain (x : ℕ → ℝ) {a b : ℝ} (hab : a<b)
    (K n : ℕ) : n ≤ sourceUpcrossingsAt x a b K ↔ SourceBoundedCrossingChain x a b n 0 K := by
  rw [sourceBoundedChain_iff_completion x hab n 0 K (Nat.zero_le K)]
  rw [upcrossingStateFrom_zero_eq_source]
  rw [sourceUpcrossingsAt_eq_bounded_count (fun i (_ : Unit) => x i) hab () K]
  have hcount : n ≤ upcrossingsBefore a b (fun i (_ : Unit) => x i) (K+1) () ↔
      upperCrossingTime a b (fun i (_ : Unit) => x i) (K+1) n () < K+1 := by
    constructor
    · exact upperCrossingTime_lt_of_le_upcrossingsBefore (by omega) hab
    · intro hn
      by_contra h
      have he := upperCrossingTime_eq_of_upcrossingsBefore_lt hab (Nat.lt_of_not_ge h)
      rw [he] at hn
      omega
  rw [hcount, ← sourceCrossing_high_clip_eq]
  cases ht : (upcrossingFirstPassageState x a b n).2 <;> simp [sourceCrossingClip]

theorem sourceBoundedChain_congr_upto (x y : ℕ → ℝ) (a b : ℝ) (n lo hi : ℕ)
    (h : SourceBoundedCrossingChain x a b n lo hi)
    (hxy : ∀ k, k≤hi → x k=y k) : SourceBoundedCrossingChain y a b n lo hi := by
  induction n generalizing lo with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,t,hs,hst,hthi,hsa,hbt,htail⟩ := h
    exact ⟨s,t,hs,hst,hthi,by rwa [← hxy s (by omega)],
      by rwa [← hxy t hthi],ih (t+1) htail⟩

theorem sourceUpcrossingsAt_reverse (x : ℕ → ℝ) {a b : ℝ} (hab : a<b) (K : ℕ) :
    sourceUpcrossingsAt (fun k => -x (K-k)) (-b) (-a) K = sourceUpcrossingsAt x a b K := by
  apply Nat.le_antisymm
  · have hchain := (sourceUpcrossingsAt_le_iff_bounded_chain (fun k => -x (K-k))
      (by linarith : -b < -a) K _).mp le_rfl
    have hr := sourceBoundedChain_reverse (fun k => -x (K-k)) (by linarith : -b < -a) K _ 0 K le_rfl hchain
    apply (sourceUpcrossingsAt_le_iff_bounded_chain x hab K _).mpr
    have hr' : SourceBoundedCrossingChain (fun k => - -x (K-(K-k))) a b
        (sourceUpcrossingsAt (fun k => -x (K-k)) (-b) (-a) K) 0 K := by
      simpa only [neg_neg, Nat.sub_self, Nat.sub_zero] using hr
    apply sourceBoundedChain_congr_upto (fun k => - -x (K-(K-k))) x a b _ 0 K hr'
    intro k hk
    simp [Nat.sub_sub_self hk]
  · apply (sourceUpcrossingsAt_le_iff_bounded_chain _ (by linarith : -b < -a) K _).mpr
    simpa only [Nat.sub_self, Nat.sub_zero] using
      sourceBoundedChain_reverse x hab K _ 0 K le_rfl
        ((sourceUpcrossingsAt_le_iff_bounded_chain x hab K _).mp le_rfl)

end ProSto.Martingales
