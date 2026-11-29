import ProSto.Markov.SourceBirthDeathInvariantPositive
import ProSto.Markov.SourceSimpleWalkPeriods
import ProSto.Markov.BernoulliTransientClassesSource
import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.SourceMarkovInitialEventMixture

/-! Special birth-and-death chains, ch-markov.tex lines 3959–3985: the simple
walk on ℕ reflected at `0`, the pure death and pure birth processes, and the
discrete-time queue reading of `p(x)` and `q(x)`. -/
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-! ### Generic monotonicity tools -/

theorem countableKernelPower_no_ascent (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ a b, a < b → K a b = 0) :
    ∀ n a b, a < b → countableKernelPower K n a b = 0 := by
  intro n
  induction n with
  | zero => intro a b hab; simp [countableKernelPower, show a ≠ b by omega]
  | succ n ih =>
    intro a b hab
    change (∑' z, countableKernelPower K n a z * K z b) = 0
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : a < z
    · rw [ih a z hz, zero_mul]
    · rw [hK z b (by omega), mul_zero]

theorem countableKernelPower_no_descent (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ a b, b < a → K a b = 0) :
    ∀ n a b, b < a → countableKernelPower K n a b = 0 := by
  intro n
  induction n with
  | zero => intro a b hab; simp [countableKernelPower, show a ≠ b by omega]
  | succ n ih =>
    intro a b hab
    change (∑' z, countableKernelPower K n a z * K z b) = 0
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z < a
    · rw [ih a z hz, zero_mul]
    · rw [hK z b (by omega), mul_zero]

/-- The real version of the birth-and-death kernel (for periods). -/
def birthDeathRealKernel (p q r : ℕ → ℝ) (x y : ℕ) : ℝ :=
  (if y + 1 = x then q x else 0) + (if y = x then r x else 0) + (if y = x + 1 then p x else 0)

theorem birthDeathRealKernel_ENN {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) :
    realKernelENN (birthDeathRealKernel p q r) = birthDeathKernel p q r := by
  funext x y
  unfold realKernelENN birthDeathRealKernel birthDeathKernel
  have a1 : 0 ≤ (if y + 1 = x then q x else 0) := by split_ifs <;> simp [h.q_nonneg]
  have a2 : 0 ≤ (if y = x then r x else 0) := by split_ifs <;> simp [h.r_nonneg]
  have a3 : 0 ≤ (if y = x + 1 then p x else 0) := by split_ifs <;> simp [h.p_nonneg]
  rw [ENNReal.ofReal_add (add_nonneg a1 a2) a3, ENNReal.ofReal_add a1 a2]
  congr 1; congr 1
  all_goals split_ifs <;> simp

theorem birthDeathRealKernel_props {p q r : ℕ → ℝ} (h : BirthDeathParams p q r) :
    (∀ x y, 0 ≤ birthDeathRealKernel p q r x y) ∧ ∀ x, ∑' y, birthDeathRealKernel p q r x y = 1 := by
  have hn : ∀ x y, 0 ≤ birthDeathRealKernel p q r x y := by
    intro x y; unfold birthDeathRealKernel
    have a1 : 0 ≤ (if y + 1 = x then q x else 0) := by split_ifs <;> simp [h.q_nonneg]
    have a2 : 0 ≤ (if y = x then r x else 0) := by split_ifs <;> simp [h.r_nonneg]
    have a3 : 0 ≤ (if y = x + 1 then p x else 0) := by split_ifs <;> simp [h.p_nonneg]
    linarith
  refine ⟨hn, fun x => ?_⟩
  have hrow := (birthDeathKernel_rows_and_measure h).1 x
  rw [← birthDeathRealKernel_ENN h] at hrow
  have e : (∑' y, birthDeathRealKernel p q r x y) = (∑' y, realKernelENN (birthDeathRealKernel p q r) x y).toReal := by
    show _ = (∑' y, ENNReal.ofReal (birthDeathRealKernel p q r x y)).toReal
    rw [ENNReal.tsum_toReal_eq (fun y => ENNReal.ofReal_ne_top)]
    exact tsum_congr (fun y => (ENNReal.toReal_ofReal (hn x y)).symm)
  rw [e, hrow, ENNReal.toReal_one]

private theorem real_positive_path_iff' (K : ℕ → ℕ → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (n : ℕ) (a b : ℕ) :
    0 < realKernelPower K n a b ↔ PositiveTransitionSequence K a b n := by
  rw [realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2]
  exact ⟨positive_transition_sequence_of_iterate_pos K n a b, iterate_pos_of_positive_transition_sequence K⟩

/-! ### Simple walk on ℕ reflected at 0 (lines 3959–3963) -/

def reflectedFairP (x : ℕ) : ℝ := if x = 0 then 1 else 1 / 2
def reflectedFairQ (x : ℕ) : ℝ := if x = 0 then 0 else 1 / 2
def reflectedFairR (_ : ℕ) : ℝ := 0

/-- Line 3961: `r≡0` and `p(x)=q(x)=1/2` for `x>0` is an admissible
birth-and-death parameter set, and under the standing hypotheses it forces
`p(0)=1`, so it determines the chain. -/
theorem reflectedFair_params :
    BirthDeathParams reflectedFairP reflectedFairQ reflectedFairR ∧
    ∀ p q : ℕ → ℝ, BirthDeathParams p q reflectedFairR → (∀ x, 0 < x → p x = 1 / 2 ∧ q x = 1 / 2) →
      p = reflectedFairP ∧ q = reflectedFairQ := by
  refine ⟨⟨fun x => by unfold reflectedFairP; split_ifs <;> norm_num,
    fun x => by unfold reflectedFairQ; split_ifs <;> norm_num, fun _ => le_rfl,
    fun x => by unfold reflectedFairP reflectedFairQ reflectedFairR; split_ifs <;> norm_num,
    by simp [reflectedFairQ]⟩, ?_⟩
  intro p q h hx
  constructor
  · funext x
    unfold reflectedFairP
    split_ifs with h0
    · subst h0; have := h.sum_one 0; rw [h.q_zero] at this; simp [reflectedFairR] at this; linarith
    · exact (hx x (Nat.pos_of_ne_zero h0)).1
  · funext x
    unfold reflectedFairQ
    split_ifs with h0
    · subst h0; exact h.q_zero
    · exact (hx x (Nat.pos_of_ne_zero h0)).2

/-- Lines 3961–3963: the reflected walk is null recurrent, of period `2`, and
the counting measure is not invariant (column `0` sums to `1/2`). -/
theorem reflectedFair_null_period_counting :
    let h := reflectedFair_params.1
    let K := birthDeathKernel reflectedFairP reflectedFairQ reflectedFairR
    let hK := (birthDeathKernel_rows_and_measure h).1
    (∀ x, chapterNullRecurrent K hK x) ∧
    (∀ x, sourceKernelPeriod (birthDeathRealKernel reflectedFairP reflectedFairQ reflectedFairR) x = 2) ∧
    (∑' x, K x 0) = ENNReal.ofReal (1 / 2) ∧
    ¬ InvariantENNWeight K (fun _ => 1) ∧ ¬ chapterInvariantMeasure K Measure.count := by
  intro h K hK
  have hp : ∀ x, 0 < reflectedFairP x := fun x => by unfold reflectedFairP; split_ifs <;> norm_num
  have hq : ∀ x, 0 < x → 0 < reflectedFairQ x := fun x hx => by
    unfold reflectedFairQ; rw [if_neg (by omega)]; norm_num
  have hγ : ∀ x, birthDeathGamma reflectedFairP reflectedFairQ x = 1 := by
    intro x
    unfold birthDeathGamma
    have e : ∀ i ∈ Finset.range x, reflectedFairQ (i + 1) = reflectedFairP (i + 1) := by
      intro i _; simp [reflectedFairQ, reflectedFairP]
    rw [Finset.prod_congr rfl e, div_self]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hp (i + 1)).ne')
  have hdiv : (∑' x, ENNReal.ofReal (birthDeathGamma reflectedFairP reflectedFairQ x)) = ⊤ := by
    simp only [hγ, ENNReal.ofReal_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hrec := ((birthDeath_recurrence_criterion h hp hq).2.2.1).2 hdiv
  have hpos := (birthDeath_positive_recurrence_criterion h hp hq).2.1
  have hns : ¬ Summable (fun y => 1 / (birthDeathGamma reflectedFairP reflectedFairQ y * reflectedFairP y)) := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ y, 1 ≤ 1 / (birthDeathGamma reflectedFairP reflectedFairQ y * reflectedFairP y) := by
      intro y; rw [hγ, one_mul]; unfold reflectedFairP; split_ifs <;> norm_num
    have := ge_of_tendsto' ht hge
    linarith
  refine ⟨fun x => ⟨hrec x, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hnp : ¬ chapterPositiveRecurrent K hK x := fun hx => hns ((hpos x).1 hx)
    by_contra hne
    exact hnp ⟨hrec x, lt_top_iff_ne_top.mpr hne⟩
  · intro x
    let R := birthDeathRealKernel reflectedFairP reflectedFairQ reflectedFairR
    obtain ⟨hk, hr⟩ := birthDeathRealKernel_props h
    have edge : ∀ a b, 0 < R a b → (b : ZMod 2) = (a : ZMod 2) + 1 := by
      intro a b hab
      simp only [R, birthDeathRealKernel, reflectedFairR] at hab
      by_cases h1 : b + 1 = a
      · subst h1; push_cast; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
      · by_cases h3 : b = a + 1
        · subst h3; push_cast; ring
        · simp [h1, h3] at hab
    have edgePos : ∀ a, 0 < R a (a + 1) ∧ 0 < R (a + 1) a := by
      intro a
      simp only [R, birthDeathRealKernel, reflectedFairR]
      refine ⟨?_, ?_⟩
      · have e1 : ¬ (a + 1 + 1 = a) := by omega
        have e2 : a + 1 ≠ a := by omega
        simp [e1, e2, hp a]
      · have e2 : a ≠ a + 1 := by omega
        have e3 : a ≠ a + 1 + 1 := by omega
        simp [e2, e3, hq (a + 1) (by omega)]
    have two : 2 ∈ PositiveRealReturnTime R x := by
      refine ⟨by decide, (real_positive_path_iff' R hk hr 2 x x).mpr ?_⟩
      exact ((PositiveTransitionSequence.nil x).snoc (edgePos x).1).snoc (edgePos x).2
    have path {a b n} (hpath : PositiveTransitionSequence R a b n) : (b : ZMod 2) = (a : ZMod 2) + n := by
      induction hpath with
      | nil => simp
      | snoc _ he ih => rw [edge _ _ he, ih, Nat.cast_succ, add_assoc]
    have gcd := sourceKernelPeriod_gcd_of_nonempty R x ⟨2, two⟩
    refine Nat.dvd_antisymm ((gcd _).mpr dvd_rfl 2 two) ((gcd _).mp ?_)
    intro n hn
    have hh := path ((real_positive_path_iff' R hk hr n x x).mp hn.2)
    simpa [ZMod.natCast_eq_zero_iff] using hh
  · have hc := birthDeathKernel_column_action (p := reflectedFairP) (q := reflectedFairQ)
      (r := reflectedFairR) (fun _ => 1) 0
    simp only [mul_one] at hc
    rw [hc]
    simp [reflectedFairR, reflectedFairQ]
  · intro hinv
    have hc := birthDeathKernel_column_action (p := reflectedFairP) (q := reflectedFairQ)
      (r := reflectedFairR) (fun _ => 1) 0
    rw [hinv 0] at hc
    simp [reflectedFairR, reflectedFairQ] at hc
    have := congrArg ENNReal.toReal hc
    norm_num at this
  · rintro ⟨_, _, hinv⟩
    have hc := birthDeathKernel_column_action (p := reflectedFairP) (q := reflectedFairQ)
      (r := reflectedFairR) (fun x => Measure.count ({x} : Set ℕ)) 0
    rw [hinv 0] at hc
    simp [reflectedFairR, reflectedFairQ] at hc
    have := congrArg ENNReal.toReal hc
    norm_num at this

/-! ### Death process (lines 3969–3973) -/

/-- Lines 3969–3973: with `p≡0` and `q>0` on ℕ*, `r=1-q` and
`P(x,·)=q(x)δ_{x-1}+(1-q(x))δ_x`; `0` is absorbing, every other state is
transient, the communication classes are singletons, and every actual chain
with this kernel has a.s. nonincreasing trajectories and is a.s. absorbed by
`0` (it reaches `0` and stays there). -/
theorem death_process_properties {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hp0 : ∀ x, p x = 0) (hq : ∀ x, 0 < x → 0 < q x) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    (∀ x, r x = 1 - q x) ∧
    (∀ x, transitionRowMeasure K x =
      ENNReal.ofReal (q x) • Measure.dirac (x - 1) + ENNReal.ofReal (1 - q x) • Measure.dirac x) ∧
    (K 0 0 = 1 ∧ ∀ y, y ≠ 0 → K 0 y = 0) ∧
    (∀ x, 0 < x → sourceStateTransient K hK x) ∧
    (∀ x, sourceCommunicationClass K x = {x}) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ), S.transition = K →
      (∀ᵐ ω ∂S.measure, ∀ n, S.trajectory ω (n + 1) ≤ S.trajectory ω n) ∧
      S.measure {ω | ∃ n, S.trajectory ω n = 0} = 1 ∧
      (∀ᵐ ω ∂S.measure, ∃ N, ∀ n, N ≤ n → S.trajectory ω n = 0) := by
  intro K hK
  have hr : ∀ x, r x = 1 - q x := fun x => by have := h.sum_one x; rw [hp0 x] at this; linarith
  have hup : ∀ a b, a < b → K a b = 0 := by
    intro a b hab
    simp only [K, birthDeathKernel_cases]
    have e1 : ¬ (b + 1 = a) := by omega
    have e2 : ¬ (b = a) := by omega
    simp only [e1, e2, if_false]
    split_ifs <;> simp [hp0]
  have hnoasc := countableKernelPower_no_ascent K hup
  have hleads_down : ∀ x, sourceKernelLeads K (x + 1) x := by
    intro x
    refine ⟨1, by omega, ?_⟩
    rw [countableKernelPower_one]
    simp [K, birthDeathKernel_cases, ENNReal.ofReal_pos.mpr (hq (x + 1) (by omega))]
  have hnot_up : ∀ a b, a < b → ¬ sourceKernelLeads K a b := by
    rintro a b hab ⟨n, _, hn⟩
    rw [hnoasc n a b hab] at hn
    exact lt_irrefl 0 hn
  have hK00 : K 0 0 = 1 := by
    simp [K, birthDeathKernel_cases, hr, h.q_zero]
  have hrows := birthDeathKernel_rows_and_measure h
  refine ⟨hr, fun x => ?_, ⟨hK00, fun y hy => ?_⟩, fun x hx => ?_, fun x => ?_, ?_⟩
  · rw [hrows.2 x, hp0, ENNReal.ofReal_zero, zero_smul, add_zero, hr]
  · exact hup 0 y (Nat.pos_of_ne_zero hy)
  · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    exact canonical_oneWayAccessibility_transient_source K hK (k + 1) k (hleads_down k)
      (hnot_up k (k + 1) (by omega))
  · ext y
    change sourceKernelCommunicates K x y ↔ y = x
    constructor
    · rintro (e | ⟨hxy, hyx⟩)
      · exact e.symm
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot_up y x hlt hyx
        · exact hnot_up x y hgt hxy
    · rintro rfl; exact sourceKernelCommunicates_refl _ _
  · intro Ω _ S hS
    -- monotone trajectories
    have hmono : ∀ᵐ ω ∂S.measure, ∀ n, S.trajectory ω (n + 1) ≤ S.trajectory ω n := by
      filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω n
      by_contra hlt
      have := hω n
      rw [hS, hup _ _ (lt_of_not_ge hlt)] at this
      exact lt_irrefl 0 this
    -- hitting probability is one from every state
    let a := sourceFirstHitProbability K hK {0}
    have hsol := (birthDeath_hitting_least_solution h).1.1
    have ha : ∀ x, a x = 1 := by
      intro x
      induction x with
      | zero => exact hsol.1
      | succ k ih =>
        have e := hsol.2 (k + 1) (by omega)
        change a (k + 1) = ENNReal.ofReal (q (k + 1)) * a (k + 1 - 1) + ENNReal.ofReal (r (k + 1)) * a (k + 1) +
          ENNReal.ofReal (p (k + 1)) * a (k + 1 + 1) at e
        rw [Nat.add_sub_cancel, ih, hp0, ENNReal.ofReal_zero, zero_mul, add_zero, mul_one] at e
        have hle : a (k + 1) ≤ 1 := prob_le_one
        have hfin : a (k + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
        have e' := congrArg ENNReal.toReal e
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.q_nonneg _), ENNReal.toReal_ofReal (h.r_nonneg _),
          hr] at e'
        have hqp := hq (k + 1) (by omega)
        have : (a (k + 1)).toReal = 1 := by
          have h2 : q (k + 1) * (a (k + 1)).toReal = q (k + 1) := by linarith
          have := mul_left_cancel₀ hqp.ne' (h2.trans (mul_one _).symm)
          exact this
        rw [← ENNReal.ofReal_toReal hfin, this, ENNReal.ofReal_one]
    -- probability of reaching 0
    have hC : MeasurableSet {ω : ℕ → ℕ | ∃ n, ω n = 0} := by
      have : {ω : ℕ → ℕ | ∃ n, ω n = 0} = ⋃ n, {ω : ℕ → ℕ | ω n = 0} := by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun n => (measurableSet_singleton 0).preimage (measurable_pi_apply n)
    have hhit : S.measure {ω | ∃ n, S.trajectory ω n = 0} = 1 := by
      have hmix := sourceMarkov_initial_event_mixture S 0 _ hC
      change S.measure {ω | ∃ n, S.trajectory ω n = 0} = _ at hmix
      rw [hmix]
      have hx (x : ℕ) : (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
          {ω : ℕ → ℕ | ∃ n, ω n = 0} = 1 := by
        have hv := (absorption_source_process_values (finiteSetCanonicalSourceProcess S.transition
          S.transition_row_sum x) K hK {0} x rfl hS).1
        have e2 : (finiteSetCanonicalSourceProcess S.transition S.transition_row_sum x).measure
            {ω | sourcePathFirstHit ({0} : Set ℕ) ((finiteSetCanonicalSourceProcess S.transition
              S.transition_row_sum x).trajectory ω) < ⊤} =
            (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
              {ω : ℕ → ℕ | ∃ n, ω n = 0} := by
          change (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
            {ω | sourcePathFirstHit ({0} : Set ℕ) ω < ⊤} = _
          rw [← everHitSet_eq_firstHit_finite]
          rfl
        rw [← e2, hv]
        exact ha x
      simp only [hx, mul_one]
      exact S.initialLaw_sum
    refine ⟨hmono, hhit, ?_⟩
    have hae : ∀ᵐ ω ∂S.measure, ∃ n, S.trajectory ω n = 0 := by
      letI := S.probability
      rw [ae_iff]
      have hm : MeasurableSet {ω | ∃ n, S.trajectory ω n = 0} := S.measurable_trajectory hC
      have := prob_compl_eq_zero_iff hm |>.mpr hhit
      simpa [Set.compl_def] using this
    filter_upwards [hmono, hae] with ω hω h0
    obtain ⟨N, hN⟩ := h0
    refine ⟨N, fun n hn => ?_⟩
    have : ∀ m, S.trajectory ω (N + m) ≤ S.trajectory ω N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => exact (hω (N + m)).trans ih
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := this m
    omega

/-! ### Birth process (lines 3973–3977) -/

/-- Lines 3973–3977: with `q≡0` and `p>0`, `r=1-p` and
`P(x,·)=(1-p(x))δ_x+p(x)δ_{x+1}`; trajectories of every actual chain are
a.s. nondecreasing; all states are transient; classes are singletons; and for
constant `p≡c` the kernel is the Bernoulli-process kernel of `xp:bernoulli`. -/
theorem birth_process_properties {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    (hq0 : ∀ x, q x = 0) (hp : ∀ x, 0 < p x) :
    let K := birthDeathKernel p q r
    let hK := (birthDeathKernel_rows_and_measure h).1
    (∀ x, r x = 1 - p x) ∧
    (∀ x, transitionRowMeasure K x =
      ENNReal.ofReal (1 - p x) • Measure.dirac x + ENNReal.ofReal (p x) • Measure.dirac (x + 1)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ), S.transition = K →
      ∀ᵐ ω ∂S.measure, ∀ n, S.trajectory ω n ≤ S.trajectory ω (n + 1)) ∧
    (∀ x, sourceStateTransient K hK x) ∧
    (∀ x, sourceCommunicationClass K x = {x}) ∧
    (∀ c : ℝ, (∀ x, p x = c) → K = sourceBernoulliKernel c) := by
  intro K hK
  have hr : ∀ x, r x = 1 - p x := fun x => by have := h.sum_one x; rw [hq0 x] at this; linarith
  have hdown : ∀ a b, b < a → K a b = 0 := by
    intro a b hab
    simp only [K, birthDeathKernel_cases]
    have e2 : ¬ (b = a) := by omega
    have e3 : ¬ (b = a + 1) := by omega
    simp only [e2, e3, if_false]
    split_ifs <;> simp [hq0]
  have hnodesc := countableKernelPower_no_descent K hdown
  have hleads_up : ∀ x, sourceKernelLeads K x (x + 1) := by
    intro x
    refine ⟨1, by omega, ?_⟩
    rw [countableKernelPower_one]
    have e : x + 1 + 1 ≠ x := by omega
    simp [K, birthDeathKernel_cases, e, ENNReal.ofReal_pos.mpr (hp x)]
  have hnot_down : ∀ a b, b < a → ¬ sourceKernelLeads K a b := by
    rintro a b hab ⟨n, _, hn⟩
    rw [hnodesc n a b hab] at hn
    exact lt_irrefl 0 hn
  have hrows := birthDeathKernel_rows_and_measure h
  refine ⟨hr, fun x => ?_, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [hrows.2 x, hq0, ENNReal.ofReal_zero, zero_smul, zero_add, hr]
  · intro Ω _ S hS
    filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω n
    by_contra hlt
    have := hω n
    rw [hS, hdown _ _ (lt_of_not_ge hlt)] at this
    exact lt_irrefl 0 this
  · exact canonical_oneWayAccessibility_transient_source K hK x (x + 1) (hleads_up x)
      (hnot_down (x + 1) x (by omega))
  · ext y
    change sourceKernelCommunicates K x y ↔ y = x
    constructor
    · rintro (e | ⟨hxy, hyx⟩)
      · exact e.symm
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot_down x y hlt hxy
        · exact hnot_down y x hgt hyx
    · rintro rfl; exact sourceKernelCommunicates_refl _ _
  · intro c hc
    funext x y
    rw [sourceBernoulliKernel_entries]
    simp only [K, birthDeathKernel_cases, hq0, hr, hc]
    by_cases h1 : y + 1 = x
    · have e1 : y ≠ x + 1 := by omega
      have e2 : y ≠ x := by omega
      simp [h1, e1, e2]
    · simp only [h1, if_false]
      by_cases h3 : y = x + 1
      · have e2 : y ≠ x := by omega
        simp [h3]
      · simp [h3]

/-! ### Discrete-time queues (lines 3983–3985) -/

/-- Line 3984–3985: for an actual birth-and-death chain, conditionally on
`{X_n=x}` (of positive probability), `p(x)` is the probability that the queue
gains one client and, for `x≥1`, `q(x)` the probability that it loses one. -/
theorem birthDeath_queue_conditional {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ)
    (hS : S.transition = birthDeathKernel p q r) (n x : ℕ)
    (hpos : S.measure {ω | S.trajectory ω n = x} ≠ 0) :
    S.measure[|{ω | S.trajectory ω n = x}] {ω | S.trajectory ω (n + 1) = x + 1} = ENNReal.ofReal (p x) ∧
    (0 < x → S.measure[|{ω | S.trajectory ω n = x}] {ω | S.trajectory ω (n + 1) + 1 = x} =
      ENNReal.ofReal (q x)) := by
  letI := S.probability
  have hm : MeasurableSet {ω | S.trajectory ω n = x} :=
    (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton x)
  have key (y : ℕ) : S.measure[|{ω | S.trajectory ω n = x}] {ω | S.trajectory ω (n + 1) = y} =
      S.transition x y := by
    rw [cond_apply hm]
    have : {ω | S.trajectory ω n = x} ∩ {ω | S.trajectory ω (n + 1) = y} =
        {ω | S.trajectory ω n = x ∧ S.trajectory ω (n + 1) = y} := rfl
    rw [this, sourceMarkovProcess_adjacent_joint, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), mul_one]
  constructor
  · rw [key, hS, birthDeathKernel_cases]
    have e1 : ¬ (x + 1 + 1 = x) := by omega
    have e2 : x + 1 ≠ x := by omega
    simp [e1, e2]
  · intro hx
    have hset : {ω | S.trajectory ω (n + 1) + 1 = x} = {ω | S.trajectory ω (n + 1) = x - 1} := by
      ext ω; simp only [Set.mem_setOf_eq]; omega
    rw [hset, key, hS, birthDeathKernel_cases]
    simp [show x - 1 + 1 = x by omega]

end ProSto.Markov
