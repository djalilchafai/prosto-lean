import ProSto.Poisson.SourceBernoulliJumpClock

/-!
# Weak Markov property of the Bernoulli process from geometric memorylessness

Source: `ch-poisson.tex`, lines 96–128 (unnumbered section "Absence de mémoire des
durées inter-sauts et propriété de Markov"). Notation and model from
`ProSto.Poisson.SourceBernoulliJumpClock`. For fixed `k, m`:
* `{B_k = m} = {T_m ≤ k < T_{m+1}} = {T_m ≤ k} ∩ {E_{m+1} > k - T_m}` (a.s.; the second
  equality everywhere);
* the inter-jump durations `E'_n` of `(B_{n+k} - B_k)_n` satisfy, on `{B_k = m}`,
  `E'_1 = E_{m+1} - (k - T_m)` and `E'_n = E_{m+n}` for `n ≥ 2`;
* memorylessness: `Loi(E_{m+1} - n ∣ E_{m+1} > n) = Loi(E_{m+1}) = Geo_{ℕ*}(p)`;
* conditionally on `{B_k = m} ∩ {E_1 = g_1, …, E_m = g_m}` (of positive probability), the
  `(E'_n)_{n ≥ 1}` are i.i.d. `Geo_{ℕ*}(p)`, a law not depending on `m, g`;
* `(B_{n+k} - B_k)_n` is a Bernoulli process from `0` with parameter `p`, independent of
  `(B_ℓ)_{0 ≤ ℓ ≤ k}`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourceENat_eq_of_forall_le_iff {x y : ℕ∞} (h : ∀ j : ℕ, x ≤ j ↔ y ≤ j) : x = y := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe b => have := (h b).2 le_rfl; simp at this
  | coe a =>
    have h1 := (h a).1 le_rfl
    induction y using ENat.recTopCoe with
    | top => simp at h1
    | coe b =>
      have h2 := (h b).2 le_rfl
      have e1 : a ≤ b := by exact_mod_cast h2
      have e2 : b ≤ a := by exact_mod_cast h1
      congr 1; omega

/-- The shifted path `j ↦ b_{j+k} - b_k`. -/
def sourceShiftPath (b : ℕ → ℕ) (k : ℕ) (j : ℕ) : ℕ := b (j + k) - b k

theorem sourceShiftPath_unitStep {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (k : ℕ) :
    SourceUnitStepPath (sourceShiftPath b k) := by
  refine ⟨by simp [sourceShiftPath], fun j => ?_⟩
  simp only [sourceShiftPath]
  have h1 := hb.2 (j + k)
  have h2 := hb.mono (show k ≤ j + k by omega)
  rw [show j + 1 + k = j + k + 1 by omega]
  omega

/-- Jump times of the shifted path on `{b_k = m}`: `T'_n = T_{m+n} - k`. -/
theorem sourceShift_jumpTime {b : ℕ → ℕ} (hb : SourceUnitStepPath b) (k m : ℕ) (hk : b k = m)
    (n : ℕ) : sourceJumpTime (sourceShiftPath b k) n = sourceJumpTime b (m + n) - k := by
  apply sourceENat_eq_of_forall_le_iff
  intro j
  rw [sourceJumpTime_le_iff (sourceShiftPath_unitStep hb k), tsub_le_iff_right,
    ← Nat.cast_add, sourceJumpTime_le_iff hb]
  simp only [sourceShiftPath]
  have := hb.mono (show k ≤ j + k by omega)
  omega

private theorem enat_sub_sub_sub (k : ℕ) {x y : ℕ∞} (hkx : (k : ℕ∞) ≤ x) (hxy : x ≤ y) :
    (y - k) - (x - k) = y - x := by
  induction x using ENat.recTopCoe with
  | top =>
    have : y = ⊤ := top_le_iff.1 hxy
    subst this; simp
  | coe a =>
    have hka : k ≤ a := by exact_mod_cast hkx
    induction y using ENat.recTopCoe with
    | top => simp [← ENat.natCast_sub]
    | coe b =>
      have hab : a ≤ b := by exact_mod_cast hxy
      rw [← ENat.natCast_sub, ← ENat.natCast_sub, ← ENat.natCast_sub, ← ENat.natCast_sub]
      congr 1; omega

private theorem enat_sub_sub_sub' {t k : ℕ} {y : ℕ∞} (htk : t ≤ k) (hky : (k : ℕ∞) ≤ y) :
    (y - t) - ((k : ℕ∞) - t) = y - k := by
  induction y using ENat.recTopCoe with
  | top => simp [← ENat.natCast_sub]
  | coe s =>
    have : k ≤ s := by exact_mod_cast hky
    rw [← ENat.natCast_sub, ← ENat.natCast_sub, ← ENat.natCast_sub, ← ENat.natCast_sub]
    congr 1; omega

/-- Pathwise: prescribing the first `n` inter-jump durations amounts to prescribing the
first `n` jump times (partial sums). -/
theorem sourceInterJump_eq_iff_jumpTime (b : ℕ → ℕ) (hh : ℕ → ℕ)
    (n : ℕ) :
    (∀ i < n, sourceInterJump b (i + 1) = hh i) ↔
      ∀ i ≤ n, sourceJumpTime b i = (∑ l ∈ Finset.range i, hh l : ℕ) := by
  constructor
  · intro hE i hi
    induction i with
    | zero => simp [sourceJumpTime_zero]
    | succ i ih =>
      have h1 := hE i (by omega)
      rw [sourceInterJump, Nat.add_sub_cancel, ih (by omega)] at h1
      by_cases htop : sourceJumpTime b (i + 1) = ⊤
      · rw [htop, ENat.top_sub_natCast] at h1; simp at h1
      · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
        rw [← hs] at h1 ⊢
        have hmono := sourceJumpTime_le_succ b i
        rw [ih (by omega), ← hs] at hmono
        have hle : ∑ l ∈ Finset.range i, hh l ≤ s := by exact_mod_cast hmono
        rw [← ENat.natCast_sub] at h1
        have h2 : s - ∑ l ∈ Finset.range i, hh l = hh i := by exact_mod_cast h1
        rw [Finset.sum_range_succ]
        congr 1
        omega
  · intro hT i hi
    rw [sourceInterJump, Nat.add_sub_cancel, hT i (by omega), hT (i + 1) (by omega),
      ← ENat.natCast_sub, Finset.sum_range_succ]
    congr 1
    omega

/-- The level event: `B_k = m ↔ T_m ≤ k < T_{m+1}`, and (everywhere)
`T_m ≤ k < T_{m+1} ↔ T_m ≤ k ∧ E_{m+1} > k - T_m`. -/
theorem sourceLevel_iff_residual (b : ℕ → ℕ) (k m : ℕ) :
    (sourceJumpTime b m ≤ k ∧ (k : ℕ∞) < sourceJumpTime b (m + 1)) ↔
      (sourceJumpTime b m ≤ k ∧ (k : ℕ∞) - sourceJumpTime b m < sourceInterJump b (m + 1)) := by
  rw [sourceInterJump, Nat.add_sub_cancel]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hle := sourceJumpTime_le_succ b m
    induction hx : sourceJumpTime b m using ENat.recTopCoe with
    | top => rw [hx] at h1; simp at h1
    | coe t =>
      try rw [hx] at h1
      try rw [hx] at hle
      have htk : t ≤ k := by exact_mod_cast h1
      induction hy : sourceJumpTime b (m + 1) using ENat.recTopCoe with
      | top => simp [← ENat.natCast_sub]
      | coe s =>
        try rw [hy] at h2
        have : k < s := by exact_mod_cast h2
        rw [← ENat.natCast_sub, ← ENat.natCast_sub]
        exact_mod_cast (show k - t < s - t by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    induction hx : sourceJumpTime b m using ENat.recTopCoe with
    | top => rw [hx] at h1; simp at h1
    | coe t =>
      try rw [hx] at h1
      try rw [hx] at h2
      have htk : t ≤ k := by exact_mod_cast h1
      induction hy : sourceJumpTime b (m + 1) using ENat.recTopCoe with
      | top => exact ENat.natCast_lt_top k
      | coe s =>
        try rw [hy] at h2
        rw [← ENat.natCast_sub, ← ENat.natCast_sub] at h2
        have : k - t < s - t := by exact_mod_cast h2
        exact_mod_cast (show k < s by omega)

/-- Geometric tail: `Geo_{ℕ*}(p)(]n, ∞]) = (1-p)^n`. -/
theorem sourceGeometricLawENat_tail (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    sourceGeometricLawENat p {x | (n : ℕ∞) < x} = ENNReal.ofReal (1 - p) ^ n := by
  rw [sourceGeometricLawENat, Measure.map_apply (measurable_of_countable _)
    (DiscreteMeasurableSpace.forall_measurableSet _)]
  have hpre : (fun g : ℕ => (g : ℕ∞)) ⁻¹' {x | (n : ℕ∞) < x} = {g : ℕ | n < g} := by
    ext g; simp
  rw [hpre, sourceGeometricLaw, Measure.sum_apply _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n)]
  have h0 : ∑ i ∈ Finset.range n, (if 1 ≤ i then ENNReal.ofReal (p * (1 - p) ^ (i - 1)) else 0) *
      Set.indicator {g : ℕ | n < g} 1 i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Set.indicator_of_notMem (by simp; exact (Finset.mem_range.1 hi).le), mul_zero]
  rw [h0, zero_add]
  have h1 : 0 ≤ 1 - p := by linarith
  have hterm : ∀ i : ℕ, (if 1 ≤ i + n then ENNReal.ofReal (p * (1 - p) ^ (i + n - 1)) else 0) *
      Set.indicator {g : ℕ | n < g} 1 (i + n) = ENNReal.ofReal (1 - p) ^ n *
      (if 1 ≤ i then ENNReal.ofReal (p * (1 - p) ^ (i - 1)) else 0) := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [Set.indicator_of_notMem (by simp)]
      simp
    · rw [Set.indicator_of_mem (by simp; omega), ite_eq_left (show 1 ≤ i + n by omega),
        ite_eq_left (show 1 ≤ i from hi)]
      simp only [Pi.one_apply, mul_one]
      rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1,
        ENNReal.ofReal_pow h1, show i + n - 1 = n + (i - 1) by omega, pow_add]
      ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, sourceGeometric_series p hp hp1, mul_one]

/-- Memorylessness of `Geo_{ℕ*}(p)` for an actual variable: `Loi(X - n ∣ X > n) = Loi(X)`
whenever the conditioning event has positive probability. -/
theorem sourceGeometric_memoryless {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ∞) (hX : Measurable X) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hlaw : P.map X = sourceGeometricLawENat p) (n : ℕ)
    (hpos : P (X ⁻¹' {x | (n : ℕ∞) < x}) ≠ 0) :
    (P[|X ⁻¹' {x | (n : ℕ∞) < x}]).map (fun ω => X ω - n) = P.map X := by
  have hA : MeasurableSet (X ⁻¹' {x | (n : ℕ∞) < x}) :=
    hX (DiscreteMeasurableSpace.forall_measurableSet _)
  have hPA : P (X ⁻¹' {x | (n : ℕ∞) < x}) = ENNReal.ofReal (1 - p) ^ n := by
    rw [← Measure.map_apply hX (DiscreteMeasurableSpace.forall_measurableSet _), hlaw,
      sourceGeometricLawENat_tail p hp hp1]
  have hne : ENNReal.ofReal (1 - p) ^ n ≠ 0 := hPA ▸ hpos
  have hnt : ENNReal.ofReal (1 - p) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hm : Measurable (fun ω => X ω - n) := (measurable_of_countable (fun x : ℕ∞ => x - n)).comp hX
  rw [hlaw]
  apply Measure.ext_of_singleton
  intro e
  rw [Measure.map_apply hm (measurableSet_singleton e), cond_apply hA, hPA]
  have hset : X ⁻¹' {x | (n : ℕ∞) < x} ∩ (fun ω => X ω - n) ⁻¹' {e} =
      X ⁻¹' {x | (n : ℕ∞) < x ∧ x - n = e} := by ext ω; simp
  rw [hset, ← Measure.map_apply hX (DiscreteMeasurableSpace.forall_measurableSet _), hlaw]
  induction e using ENat.recTopCoe with
  | top =>
    have : {x : ℕ∞ | (n : ℕ∞) < x ∧ x - n = ⊤} = {⊤} := by
      ext x
      induction x using ENat.recTopCoe with
      | top => simp
      | coe a => simp [← ENat.natCast_sub]
    rw [this, sourceGeometricLawENat_top, mul_zero]
  | coe a =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have : {x : ℕ∞ | (n : ℕ∞) < x ∧ x - n = ((0 : ℕ) : ℕ∞)} = ∅ := by
        ext x
        induction x using ENat.recTopCoe with
        | top => simp
        | coe c =>
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          have : n < c := by exact_mod_cast h1
          rw [← ENat.natCast_sub] at h2
          have : c - n = 0 := by exact_mod_cast h2
          omega
      rw [this, measure_empty, mul_zero, sourceGeometricLawENat_coe,
        sourceGeometricLaw_singleton]
      simp
    · have : {x : ℕ∞ | (n : ℕ∞) < x ∧ x - n = (a : ℕ∞)} = {((n + a : ℕ) : ℕ∞)} := by
        ext x
        induction x using ENat.recTopCoe with
        | top =>
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ENat.top_sub_natCast]
          constructor
          · rintro ⟨_, h⟩; exact absurd h (ENat.natCast_ne_top a).symm
          · intro h; exact absurd h (ENat.natCast_ne_top _).symm
        | coe c =>
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_inj]
          rw [← ENat.natCast_sub]
          constructor
          · rintro ⟨h1, h2⟩
            have : n < c := by exact_mod_cast h1
            have : c - n = a := by exact_mod_cast h2
            omega
          · intro h
            subst h
            exact ⟨by exact_mod_cast (show n < n + a by omega), by congr 1; omega⟩
      rw [this, sourceGeometricLawENat_coe, sourceGeometricLawENat_coe,
        sourceGeometricLaw_singleton, sourceGeometricLaw_singleton, ite_eq_left (show 1 ≤ n + a by omega),
        ite_eq_left (show 1 ≤ a from ha)]
      have h1 : 0 ≤ 1 - p := by linarith
      rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1,
        ENNReal.ofReal_pow h1, show n + a - 1 = n + (a - 1) by omega, pow_add]
      calc _ = ((ENNReal.ofReal (1 - p) ^ n)⁻¹ * ENNReal.ofReal (1 - p) ^ n) *
            (ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ (a - 1)) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hne hnt, one_mul]


private theorem enat_eq_add_of_sub {k s : ℕ} {x : ℕ∞} (hx : (k : ℕ∞) < x) (h : x - k = s) :
    x = ((k + s : ℕ) : ℕ∞) := by
  induction x using ENat.recTopCoe with
  | top => rw [ENat.top_sub_natCast] at h; exact absurd h (ENat.natCast_ne_top s).symm
  | coe a =>
    have hka : k < a := by exact_mod_cast hx
    rw [← ENat.natCast_sub] at h
    have : a - k = s := by exact_mod_cast h
    congr 1; omega

theorem sourceGeometricLaw_prod (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hh : ℕ → ℕ)
    (hh1 : ∀ l, 1 ≤ hh l) (r : ℕ) :
    ∏ i ∈ Finset.range r, sourceGeometricLaw p {hh i} =
      ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ ((∑ l ∈ Finset.range r, hh l) - r) := by
  have hsum : ∀ m, ∑ i ∈ Finset.range m, (hh i - 1) = (∑ l ∈ Finset.range m, hh l) - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h2 : m ≤ ∑ l ∈ Finset.range m, hh l := by
        calc m = ∑ l ∈ Finset.range m, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun l _ => hh1 l)
      have h3 := hh1 m
      omega
  simp_rw [sourceGeometricLaw_singleton, ite_eq_left (hh1 _)]
  have h1 : 0 ≤ 1 - p := by linarith
  simp_rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    hsum]

namespace SourceBernoulliModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
  (M : SourceBernoulliModel P p)

/-- The shifted increments `Y'_j = Y_{j+k}` (`j ≥ 1`) still form a Bernoulli model. -/
def shift (k : ℕ) : SourceBernoulliModel P p where
  Y j := M.Y (j + k)
  measurable_Y j hj := M.measurable_Y (j + k) (by omega)
  iIndep_Y := by
    have h := M.iIndep_Y.precomp (g := fun j => j + k) (add_left_injective k)
    have e : (fun j => M.Y (j + 1 + k)) = fun i => M.Y (i + k + 1) :=
      funext fun j => by rw [show j + 1 + k = j + k + 1 by omega]
    rw [e]
    exact h
  law_Y j hj := M.law_Y (j + k) (by omega)

theorem B_mono_raw (ω : Ω) {a c : ℕ} (h : a ≤ c) : M.B a ω ≤ M.B c ω :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl h)

/-- `B'_n = B_{n+k} - B_k`. -/
theorem shift_B (k n : ℕ) (ω : Ω) : (M.shift k).B n ω = M.B (n + k) ω - M.B k ω := by
  induction n with
  | zero => simp [SourceBernoulliModel.B, sourceBernoulliPath]
  | succ n ih =>
    change sourceBernoulliPath (fun j => M.Y (j + k) ω) (n + 1) = _
    rw [sourceBernoulliPath_succ]
    change (M.shift k).B n ω + M.Y (n + 1 + k) ω = _
    rw [ih, show n + 1 + k = n + k + 1 by omega]
    change _ = sourceBernoulliPath (fun j => M.Y j ω) (n + k + 1) - M.B k ω
    rw [sourceBernoulliPath_succ]
    have := M.B_mono_raw ω (show k ≤ n + k by omega)
    change M.B (n + k) ω - M.B k ω + M.Y (n + k + 1) ω = M.B (n + k) ω + M.Y (n + k + 1) ω - M.B k ω
    omega

theorem shift_path (k : ℕ) (ω : Ω) :
    (fun j => (M.shift k).B j ω) = sourceShiftPath (fun j => M.B j ω) k :=
  funext fun j => M.shift_B k j ω

/-- Lines 100–102: almost surely, for all `k, m`,
`{B_k = m} = {T_m ≤ k < T_{m+1}} = {T_m ≤ k} ∩ {E_{m+1} > k - T_m}`. -/
theorem level_event (k m : ℕ) :
    ∀ᵐ ω ∂P, (M.B k ω = m ↔ M.T m ω ≤ k ∧ (k : ℕ∞) < M.T (m + 1) ω) ∧
      (M.T m ω ≤ k ∧ (k : ℕ∞) < M.T (m + 1) ω ↔
        M.T m ω ≤ k ∧ (k : ℕ∞) - M.T m ω < M.E (m + 1) ω) := by
  filter_upwards [M.ae_unitStep] with ω hb
  exact ⟨sourcePath_eq_iff_jumpTime hb k m, sourceLevel_iff_residual _ k m⟩

/-- Lines 103–109: on `{B_k = m}`, the inter-jump durations `E'_n` of `(B_{n+k} - B_k)_n` are
`E'_1 = E_{m+1} - (k - T_m)` and `E'_n = E_{m+n}` for `n ≥ 2` (almost surely). -/
theorem shifted_gaps (k m : ℕ) :
    ∀ᵐ ω ∂P, M.B k ω = m →
      sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) 1 =
          M.E (m + 1) ω - ((k : ℕ∞) - M.T m ω) ∧
      ∀ n, 2 ≤ n → sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) n = M.E (m + n) ω := by
  filter_upwards [M.ae_unitStep] with ω hb hk
  have hsh : ∀ n, sourceJumpTime (fun j => M.B (j + k) ω - M.B k ω) n = M.T (m + n) ω - k :=
    fun n => sourceShift_jumpTime hb k m hk n
  have hTm : M.T m ω ≤ k := (sourceJumpTime_le_iff hb m k).2 hk.ge
  have hTm1 : (k : ℕ∞) < M.T (m + 1) ω := by
    rw [lt_iff_not_ge]; change ¬ sourceJumpTime _ (m + 1) ≤ k
    rw [sourceJumpTime_le_iff hb]; change ¬ m + 1 ≤ M.B k ω; omega
  refine ⟨?_, fun n hn => ?_⟩
  · rw [sourceInterJump, hsh, hsh, Nat.sub_self, add_zero, tsub_eq_zero_of_le hTm, tsub_zero,
      E_eq, Nat.add_sub_cancel]
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hTm)
    rw [← ht] at hTm ⊢
    exact (enat_sub_sub_sub' (by exact_mod_cast hTm) hTm1.le).symm
  · rw [sourceInterJump, hsh, hsh, E_eq, show m + n - 1 = m + (n - 1) by omega]
    apply enat_sub_sub_sub k
    · exact hTm1.le.trans (sourceJumpTime_mono hb (show m + 1 ≤ m + (n - 1) by omega))
    · exact sourceJumpTime_mono hb (show m + (n - 1) ≤ m + n by omega)

theorem measurableSet_level (k m : ℕ) (g : ℕ → ℕ∞) :
    MeasurableSet {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i} :=
  measurableSet_setOfPred.2 ((measurableSet_setOfPred.1
    (measurableSet_eq_fun (M.measurable_B k) measurable_const)).and
    (Measurable.forall fun i => measurable_const.imp (measurableSet_setOfPred.1
      (measurableSet_eq_fun (M.measurable_E (i + 1)) measurable_const))))

/-- Lines 111–122: conditionally on `{B_k = m} ∩ {E_1 = g_1, …, E_m = g_m}` (of positive
probability), the joint law of `E'_1, …, E'_r` is `Geo_{ℕ*}(p)^{⊗ r}`. -/
theorem cond_shifted_gaps [IsProbabilityMeasure P] (hp : 0 < p) (hp1 : p ≤ 1) (k m : ℕ)
    (g : ℕ → ℕ∞) (hC : P {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i} ≠ 0)
    (r : ℕ) (h : ℕ → ℕ∞) :
    P[{ω | ∀ i < r, (M.shift k).E (i + 1) ω = h i} |
        {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}] =
      ∏ i ∈ Finset.range r, sourceGeometricLawENat p {h i} := by
  classical
  set C := {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i} with hCdef
  have hCm : MeasurableSet C := M.measurableSet_level k m g
  have hCt : P C ≠ ⊤ := measure_ne_top P C
  -- a good sample in `C`
  have hgood : ∀ᵐ ω ∂P, SourceUnitStepPath (fun j => M.B j ω) ∧
      ∀ n, 1 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ M.E n ω = a := by
    filter_upwards [M.ae_unitStep, M.ae_E_pos_nat hp] with ω h1 h2 using ⟨h1, h2⟩
  obtain ⟨ω0, hω0C, hω0b, hω0E⟩ : ∃ ω, ω ∈ C ∧ SourceUnitStepPath (fun j => M.B j ω) ∧
      ∀ n, 1 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ M.E n ω = a := by
    by_contra hne
    push Not at hne
    apply hC
    apply measure_mono_null _ (ae_iff.1 hgood)
    intro ω hω hgω
    exact absurd hgω.2 (by push Not; exact hne ω hω hgω.1)
  have hall : ∀ i < m, ∃ a : ℕ, 1 ≤ a ∧ g i = a := by
    intro i hi
    obtain ⟨a, ha, hae⟩ := hω0E (i + 1) (by omega)
    exact ⟨a, ha, (hω0C.2 i hi).symm.trans hae⟩
  let gg : ℕ → ℕ := fun l => if hl : l < m then Classical.choose (hall l hl) else 1
  have gg1 : ∀ l, 1 ≤ gg l := by
    intro l; simp only [gg]; split_ifs with hl
    · exact (Classical.choose_spec (hall l hl)).1
    · exact le_rfl
  have hgg : ∀ i < m, g i = gg i := by
    intro i hi; simp only [gg, dite_eq_left hi]
    exact (Classical.choose_spec (hall i hi)).2
  let t : ℕ → ℕ := fun i => ∑ l ∈ Finset.range i, gg l
  have htsucc : ∀ i, t (i + 1) = t i + gg i := fun i => Finset.sum_range_succ _ _
  have ht : StrictMono t := strictMono_nat_of_lt_succ (fun i => by
    rw [htsucc]; have := gg1 i; omega)
  have ht0 : t 0 = 0 := by simp [t]
  have hCE : ∀ ω, (∀ i < m, M.E (i + 1) ω = g i) ↔ ∀ i ≤ m, M.T i ω = t i := by
    intro ω
    exact (forall₂_congr (fun i hi => by rw [hgg i hi]; rfl)).trans
      (sourceInterJump_eq_iff_jumpTime (fun j => M.B j ω) gg m)
  have htm : t m ≤ k := by
    have h1 := (hCE ω0).1 hω0C.2 m le_rfl
    have h2 := (sourceJumpTime_le_iff hω0b m k).2 hω0C.1.ge
    change M.T m ω0 ≤ k at h2
    rw [h1] at h2
    exact_mod_cast h2
  have hmk : m ≤ k := (ht.id_le m).trans htm
  -- probability of the conditioning event
  have hPC : P C = ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (k - m) := by
    have hae : C =ᵐ[P] {ω | (∀ i ≤ m, M.T i ω = t i) ∧ ¬ M.T (m + 1) ω ≤ k} := by
      filter_upwards [M.ae_unitStep] with ω hb
      change (M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i) ↔ _
      rw [hCE ω]
      constructor
      · rintro ⟨hk, hT⟩
        refine ⟨hT, ?_⟩
        change ¬ sourceJumpTime _ (m + 1) ≤ k
        rw [sourceJumpTime_le_iff hb]; change ¬ m + 1 ≤ M.B k ω; omega
      · rintro ⟨hT, hlast⟩
        refine ⟨?_, hT⟩
        have h1 : M.T m ω ≤ k := by rw [hT m le_rfl]; exact_mod_cast htm
        change sourceJumpTime _ m ≤ k at h1
        change ¬ sourceJumpTime _ (m + 1) ≤ k at hlast
        rw [sourceJumpTime_le_iff hb] at h1 hlast
        change m ≤ M.B k ω at h1
        change ¬ m + 1 ≤ M.B k ω at hlast
        omega
    rw [measure_congr hae, M.prob_jumpTimes_cylinder ht ht0 m k htm]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have : {ω | ∀ i < 0, (M.shift k).E (i + 1) ω = h i} = Set.univ := by ext ω; simp
    rw [this, cond_apply hCm, Set.inter_univ, ENNReal.inv_mul_cancel hC hCt]
    simp
  by_cases hallh : ∀ i < r, ∃ a : ℕ, 1 ≤ a ∧ h i = a
  · let hh : ℕ → ℕ := fun l => if hl : l < r then Classical.choose (hallh l hl) else 1
    have hh1 : ∀ l, 1 ≤ hh l := by
      intro l; simp only [hh]; split_ifs with hl
      · exact (Classical.choose_spec (hallh l hl)).1
      · exact le_rfl
    have hhh : ∀ i < r, h i = hh i := by
      intro i hi; simp only [hh, dite_eq_left hi]
      exact (Classical.choose_spec (hallh i hi)).2
    let sj : ℕ → ℕ := fun j => ∑ l ∈ Finset.range j, hh l
    have hssucc : ∀ j, sj (j + 1) = sj j + hh j := fun j => Finset.sum_range_succ _ _
    have hs0 : sj 0 = 0 := by simp [sj]
    have hsr : r ≤ sj r := by
      calc r = ∑ l ∈ Finset.range r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun l _ => hh1 l)
    let u : ℕ → ℕ := fun i => if i ≤ m then t i else k + sj (i - m)
    have hu : StrictMono u := strictMono_nat_of_lt_succ (fun i => by
      simp only [u]
      rcases lt_trichotomy i m with him | him | him
      · rw [ite_eq_left him.le, ite_eq_left (show i + 1 ≤ m by omega)]; exact ht (Nat.lt_succ_self i)
      · subst him
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), show i + 1 - i = 0 + 1 by omega, hssucc, hs0]
        have := hh1 0; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - m = (i - m) + 1 by omega,
          hssucc]
        have := hh1 (i - m); omega)
    have hu0 : u 0 = 0 := by simp [u, ht0]
    have hum : u (m + r) = k + sj r := by
      simp only [u]; rw [ite_eq_right (by omega), show m + r - m = r by omega]
    have hSE : ∀ ω, (∀ i < r, (M.shift k).E (i + 1) ω = h i) ↔
        ∀ j ≤ r, sourceJumpTime (fun j => (M.shift k).B j ω) j = sj j := by
      intro ω
      change (∀ i < r, sourceInterJump (fun j => (M.shift k).B j ω) (i + 1) = h i) ↔ _
      exact (forall₂_congr (fun i hi => by rw [hhh i hi])).trans
        (sourceInterJump_eq_iff_jumpTime (fun j => (M.shift k).B j ω) hh r)
    have hae : C ∩ {ω | ∀ i < r, (M.shift k).E (i + 1) ω = h i} =ᵐ[P]
        {ω | (∀ i ≤ m + r, M.T i ω = u i) ∧ ¬ M.T (m + r + 1) ω ≤ (u (m + r) : ℕ)} := by
      filter_upwards [M.ae_unitStep] with ω hb
      change ((M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i) ∧
        ∀ i < r, (M.shift k).E (i + 1) ω = h i) ↔ _
      rw [hCE ω, hSE ω, M.shift_path k ω]
      constructor
      · rintro ⟨⟨hk, hT⟩, hT'⟩
        have hsh := sourceShift_jumpTime hb k m hk
        have hTi : ∀ i ≤ m + r, M.T i ω = u i := by
          intro i hi
          by_cases him : i ≤ m
          · rw [hT i him]; simp only [u, ite_eq_left him]
          · have hj := hT' (i - m) (by omega)
            rw [hsh, show m + (i - m) = i by omega] at hj
            have hlt : (k : ℕ∞) < M.T i ω := by
              rw [lt_iff_not_ge]; change ¬ sourceJumpTime _ i ≤ k
              rw [sourceJumpTime_le_iff hb]; change ¬ i ≤ M.B k ω; omega
            rw [enat_eq_add_of_sub hlt hj]
            simp only [u, ite_eq_right him]
        exact ⟨hTi, fun hle => absurd hle (not_le.2 (sourceJumpTime_lt_succ hb _ _ (hTi _ le_rfl)))⟩
      · rintro ⟨hT, _⟩
        have hTt : ∀ i ≤ m, M.T i ω = t i := fun i hi => by
          rw [hT i (by omega)]; simp only [u, ite_eq_left hi]
        have hk : M.B k ω = m := by
          have h1 : M.T m ω ≤ k := by rw [hTt m le_rfl]; exact_mod_cast htm
          have h2 : ¬ M.T (m + 1) ω ≤ k := by
            rw [hT (m + 1) (by omega)]
            simp only [u, ite_eq_right (show ¬ m + 1 ≤ m by omega), show m + 1 - m = 0 + 1 by omega,
              hssucc, hs0]
            have := hh1 0
            exact_mod_cast (show ¬ k + (0 + hh 0) ≤ k by omega)
          change sourceJumpTime _ m ≤ k at h1
          change ¬ sourceJumpTime _ (m + 1) ≤ k at h2
          rw [sourceJumpTime_le_iff hb] at h1 h2
          change m ≤ M.B k ω at h1
          change ¬ m + 1 ≤ M.B k ω at h2
          omega
        refine ⟨⟨hk, hTt⟩, fun j hj => ?_⟩
        rw [sourceShift_jumpTime hb k m hk]
        change M.T (m + j) ω - (k : ℕ∞) = ((sj j : ℕ) : ℕ∞)
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [add_zero, hTt m le_rfl, hs0]
          exact tsub_eq_zero_of_le (by exact_mod_cast htm)
        · rw [hT (m + j) (by omega)]
          simp only [u, ite_eq_right (show ¬ m + j ≤ m by omega), show m + j - m = j by omega]
          rw [← ENat.natCast_sub]
          congr 1; omega
    rw [cond_apply hCm, measure_congr hae, M.prob_jumpTimes_cylinder hu hu0 (m + r) _ le_rfl,
      hPC, hum]
    rw [Finset.prod_congr rfl (fun i hi => by
      rw [hhh i (Finset.mem_range.1 hi), sourceGeometricLawENat_coe]),
      sourceGeometricLaw_prod p hp hp1 hh hh1 r]
    have hPC0 : ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (k - m) ≠ 0 := hPC ▸ hC
    have hPCt : ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (k - m) ≠ ⊤ := hPC ▸ hCt
    rw [show k + sj r - (m + r) = (k - m) + (sj r - r) by omega, pow_add, pow_add]
    calc _ = ((ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (k - m))⁻¹ *
          (ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (k - m))) *
          (ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (sj r - r)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hPC0 hPCt, one_mul]
  · push Not at hallh
    obtain ⟨i, hi, hhi⟩ := hallh
    have hz : sourceGeometricLawENat p {h i} = 0 := by
      induction hge : h i using ENat.recTopCoe with
      | top => exact sourceGeometricLawENat_top p
      | coe a =>
        rw [sourceGeometricLawENat_coe, sourceGeometricLaw_singleton]
        have : ¬ 1 ≤ a := fun ha => hhi a ha hge
        simp [this]
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) hz, cond_apply hCm]
    have hnull : P {ω | (M.shift k).E (i + 1) ω = h i} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(M.shift k).ae_E_pos_nat hp] with ω hω
      obtain ⟨a, ha, hae⟩ := hω (i + 1) (by omega)
      intro hmem
      exact hhi a ha ((show (M.shift k).E (i + 1) ω = h i from hmem).symm.trans hae)
    rw [measure_mono_null (fun ω (hω : ω ∈ C ∩ {ω | ∀ i < r, (M.shift k).E (i + 1) ω = h i}) =>
      (show (M.shift k).E (i + 1) ω = h i from hω.2 i hi)) hnull, mul_zero]

/-- Lines 117–122: conditionally on `{B_k = m} ∩ {E_1 = g_1, …, E_m = g_m}`, the
`(E'_n)_{n ≥ 1}` are i.i.d. of law `Geo_{ℕ*}(p)` (independent of `m` and `g`). -/
theorem cond_shifted_gaps_iid [IsProbabilityMeasure P] (hp : 0 < p) (hp1 : p ≤ 1) (k m : ℕ)
    (g : ℕ → ℕ∞) (hC : P {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i} ≠ 0) :
    iIndepFun (fun i => (M.shift k).E (i + 1))
        (P[|{ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}]) ∧
      ∀ n, 1 ≤ n → (P[|{ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}]).map
        ((M.shift k).E n) = sourceGeometricLawENat p := by
  have := cond_isProbabilityMeasure hC
  have := sourceGeometricLawENat_isProbability p hp hp1
  have key := sourceIIndepFun_of_jointPointMass (fun i => (M.shift k).E (i + 1))
    (fun i => (M.shift k).measurable_E (i + 1)) (sourceGeometricLawENat p)
    (fun r h => M.cond_shifted_gaps hp hp1 k m g hC r h)
  refine ⟨key.1, fun n hn => ?_⟩
  have := key.2 (n - 1)
  rwa [show n - 1 + 1 = n by omega] at this

/-- Lines 124–128: `(B_{n+k} - B_k)_n` is independent of `(B_ℓ)_{0 ≤ ℓ ≤ k}`. -/
theorem shift_indep (k : ℕ) :
    IndepFun (fun ω (n : ℕ) => M.B (n + k) ω - M.B k ω) (fun ω (ℓ : Fin (k + 1)) => M.B ℓ ω) P := by
  let mY : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (M.Y (i + 1)) inferInstance
  have hI : iIndep mY P := (iIndepFun_iff_iIndep _ _ _).1 M.iIndep_Y
  have hle : ∀ i, mY i ≤ ‹MeasurableSpace Ω› := fun i => (M.measurable_Y (i + 1) (by omega)).comap_le
  have hInd := indep_iSup_of_disjoint hle hI (S := {i | k ≤ i}) (T := {i | i < k})
    (Set.disjoint_left.2 (fun i h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega))
  have hYS : ∀ i, k ≤ i → Measurable[⨆ j ∈ {i | k ≤ i}, mY j] (M.Y (i + 1)) := fun i hi =>
    (comap_measurable (M.Y (i + 1))).mono (le_iSup₂ (f := fun j (_ : j ∈ {i | k ≤ i}) => mY j) i hi)
      le_rfl
  have hYT : ∀ i, i < k → Measurable[⨆ j ∈ {i | i < k}, mY j] (M.Y (i + 1)) := fun i hi =>
    (comap_measurable (M.Y (i + 1))).mono (le_iSup₂ (f := fun j (_ : j ∈ {i | i < k}) => mY j) i hi)
      le_rfl
  have hF : Measurable[⨆ j ∈ {i | k ≤ i}, mY j] (fun ω (n : ℕ) => M.B (n + k) ω - M.B k ω) := by
    refine @Measurable.of_eval Ω ℕ (fun _ => ℕ) (⨆ j ∈ {i | k ≤ i}, mY j) (fun _ => inferInstance)
      _ (fun n => ?_)
    have e : (fun ω => M.B (n + k) ω - M.B k ω) = fun ω => ∑ j ∈ Finset.Icc 1 n, M.Y (j + k) ω :=
      funext fun ω => (M.shift_B k n ω).symm
    rw [e]
    refine Finset.measurable_sum _ (fun j hj => ?_)
    have hj1 := (Finset.mem_Icc.1 hj).1
    have := hYS (j - 1 + k) (by omega)
    rwa [show j - 1 + k + 1 = j + k by omega] at this
  have hG : Measurable[⨆ j ∈ {i | i < k}, mY j] (fun ω (ℓ : Fin (k + 1)) => M.B ℓ ω) := by
    refine @Measurable.of_eval Ω (Fin (k + 1)) (fun _ => ℕ) (⨆ j ∈ {i | i < k}, mY j)
      (fun _ => inferInstance) _ (fun ℓ => ?_)
    show Measurable[⨆ j ∈ {i | i < k}, mY j] (fun ω => ∑ j ∈ Finset.Icc 1 (ℓ : ℕ), M.Y j ω)
    refine Finset.measurable_sum _ (fun j hj => ?_)
    have hj1 := Finset.mem_Icc.1 hj
    have := hYT (j - 1) (by have := ℓ.isLt; omega)
    rwa [show j - 1 + 1 = j by omega] at this
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd hF.comap_le) hG.comap_le

end SourceBernoulliModel

/-! ## Source endpoints (`ch-poisson.tex`, lines 96–128) -/

/-- Lines 100–102. -/
theorem source_bernoulli_level_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (M : SourceBernoulliModel P p) (k m : ℕ) :
    ∀ᵐ ω ∂P, (M.B k ω = m ↔ M.T m ω ≤ k ∧ (k : ℕ∞) < M.T (m + 1) ω) ∧
      (M.T m ω ≤ k ∧ (k : ℕ∞) < M.T (m + 1) ω ↔
        M.T m ω ≤ k ∧ (k : ℕ∞) - M.T m ω < M.E (m + 1) ω) :=
  M.level_event k m

/-- Lines 103–109: the inter-jump durations `E'` of `(B_{n+k} - B_k)_n` (literally defined by
the same jump-time construction) satisfy, on `{B_k = m}`, `E'_1 = E_{m+1} - (k - T_m)` and
`E'_n = E_{m+n}` (`n ≥ 2`); `(B_{n+k} - B_k)_n` is the Bernoulli process of the shifted
increments, so `E'` are also the durations of that model. -/
theorem source_bernoulli_shifted_gaps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (M : SourceBernoulliModel P p) (k m : ℕ) :
    (∀ n ω, sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) n = (M.shift k).E n ω) ∧
    ∀ᵐ ω ∂P, M.B k ω = m →
      sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) 1 =
          M.E (m + 1) ω - ((k : ℕ∞) - M.T m ω) ∧
      ∀ n, 2 ≤ n → sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) n = M.E (m + n) ω := by
  refine ⟨fun n ω => ?_, M.shifted_gaps k m⟩
  change _ = sourceInterJump (fun j => (M.shift k).B j ω) n
  rw [M.shift_path k ω]
  rfl

/-- Lines 113–116: memorylessness, `Loi(E_{m+1} - n ∣ E_{m+1} > n) = Loi(E_{m+1}) =
Geo_{ℕ*}(p)`; the conditioning event has probability `(1-p)^n` (positive iff `p < 1` or
`n = 0`; in the source it contains the event `{B_k = m, E_1 = g_1, …}` with `n = k - t_m`). -/
theorem source_bernoulli_gap_memoryless {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (M : SourceBernoulliModel P p) (hp : 0 < p) (hp1 : p ≤ 1)
    (m n : ℕ) :
    P (M.E (m + 1) ⁻¹' {x | (n : ℕ∞) < x}) = ENNReal.ofReal (1 - p) ^ n ∧
    (P (M.E (m + 1) ⁻¹' {x | (n : ℕ∞) < x}) ≠ 0 →
      (P[|M.E (m + 1) ⁻¹' {x | (n : ℕ∞) < x}]).map (fun ω => M.E (m + 1) ω - n) =
        P.map (M.E (m + 1))) ∧
    P.map (M.E (m + 1)) = (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞)) := by
  have hlaw := (M.gaps_iid hp hp1).2 (m + 1) (by omega)
  refine ⟨?_, fun hpos => sourceGeometric_memoryless P _ (M.measurable_E _) p hp hp1 hlaw n hpos,
    hlaw⟩
  rw [← Measure.map_apply (M.measurable_E _) (DiscreteMeasurableSpace.forall_measurableSet _), hlaw]
  exact sourceGeometricLawENat_tail p hp hp1 n

/-- Lines 111–112 and 117–122: conditionally on `{B_k = m} ∩ {E_1 = g_1, …, E_m = g_m}`
(positive probability), `E'_1, E'_2, …` are i.i.d. of law `Geo_{ℕ*}(p)`; the joint law of any
finite family is the product and depends neither on `m` nor on `g`. -/
theorem source_bernoulli_shifted_gaps_conditional_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (M : SourceBernoulliModel P p)
    (hp : 0 < p) (hp1 : p ≤ 1) (k m : ℕ) (g : ℕ → ℕ∞)
    (hC : P {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i} ≠ 0) :
    (∀ (r : ℕ) (h : ℕ → ℕ∞),
      P[{ω | ∀ i < r, sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) (i + 1) = h i} |
          {ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}] =
        ∏ i ∈ Finset.range r, (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞)) {h i}) ∧
    iIndepFun (fun i ω => sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) (i + 1))
        (P[|{ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}]) ∧
    ∀ n, 1 ≤ n → (P[|{ω | M.B k ω = m ∧ ∀ i < m, M.E (i + 1) ω = g i}]).map
        (fun ω => sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) n) =
      (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞)) := by
  have e : ∀ n, (fun ω => sourceInterJump (fun j => M.B (j + k) ω - M.B k ω) n) =
      (M.shift k).E n := fun n => funext fun ω => (source_bernoulli_shifted_gaps M k m).1 n ω
  refine ⟨fun r h => ?_, ?_, fun n hn => ?_⟩
  · have := M.cond_shifted_gaps hp hp1 k m g hC r h
    simp only [← e] at this
    exact this
  · have := (M.cond_shifted_gaps_iid hp hp1 k m g hC).1
    simp only [← e] at this
    exact this
  · rw [e n]
    exact (M.cond_shifted_gaps_iid hp hp1 k m g hC).2 n hn

/-- Lines 96–99, 124 and 127–128 (weak Markov property): `(B_{n+k} - B_k)_n` is the Bernoulli
process (from `0`, parameter `p`) of the i.i.d. `Bin(1,p)` increments `Y'_j = Y_{j+k}`, and it is
independent of `(B_ℓ)_{0 ≤ ℓ ≤ k}`. -/
theorem source_bernoulli_weak_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (M : SourceBernoulliModel P p) (k : ℕ) :
    (∀ j, (M.shift k).Y j = M.Y (j + k)) ∧
    (∀ n ω, M.B (n + k) ω - M.B k ω = (M.shift k).B n ω) ∧
    (∀ ω, M.B (0 + k) ω - M.B k ω = 0) ∧
    iIndepFun (fun j => (M.shift k).Y (j + 1)) P ∧
    (∀ j, 1 ≤ j → P.map ((M.shift k).Y j) = sourceBernoulliLaw p) ∧
    IndepFun (fun ω (n : ℕ) => M.B (n + k) ω - M.B k ω) (fun ω (ℓ : Fin (k + 1)) => M.B ℓ ω) P :=
  ⟨fun _ => rfl, fun n ω => (M.shift_B k n ω).symm, fun ω => by simp,
    (M.shift k).iIndep_Y, (M.shift k).law_Y, M.shift_indep k⟩

end ProSto.Poisson
