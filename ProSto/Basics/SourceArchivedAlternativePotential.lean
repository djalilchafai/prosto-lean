import ProSto.Basics.SourceIntegrabilityTails
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! ch-rappels.tex, proof of theorem `ui`, LaTeX-commented ("skipable") alternative
construction of a de la Vallée Poussin potential (lines 779–819):
`φ(x) = ∫_0^x φ'(t) dt`, `φ' = ∑_{n≥1} u_n 1_{[n,n+1)}`, `u_n = ∑_{m≥1} 1_{x_m ≤ n}`.

* Correct parts (formalized): `φ ∈ Φ` (`u_n → ∞`, `φ ≥ 0`, increasing, `φ(x)/x → ∞`),
  convexity, the displayed integrability chain line by line, the final bound by
  `∑_m 2^{-m} = 1` under `sup_i E(|X_i| 1_{|X_i| ≥ x_m}) ≤ 2^{-m}`, and the choice of such
  `x_m ↗ +∞` from property (i) (`SourceUIDefinition`).
* The literal "croissance modérée" part is FALSE: `φ' = 0` on `[0, max(1,⌈x_1⌉))`, so
  `φ'(2x) ≤ c φ'(x)` and `φ(2x) ≤ C φ(x)` fail for every constant and every admissible
  sequence, `u_{2n} ≤ 2 u_n` fails e.g. for `x_m = m + 1`, and `φ(1) = 0` makes
  `φ(x) ≤ C² φ(1) x^{log₂ C}` false. Labelled counterexamples are given.
* Corrected companion: with `x_m ≥ m` one gets directly `φ(x) ≤ x²` (no doubling
  argument), and the assembled theorem `source_archived_potential_corrected`.

Indexing: the source index `m ≥ 1` is `m + 1` here (`m : ℕ`), so `x_m ≥ m` reads
`m + 1 ≤ x m` and `2^{-m}` reads `2⁻¹ ^ (m + 1)`. Expectations of nonnegative quantities
are lower Lebesgue integrals in `[0,∞]`, so no Bochner junk value is involved. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

/-- `u_n = ∑_{m ≥ 1} 1_{x_m ≤ n}` (the source index `m ≥ 1` is `m + 1` here). -/
def altPotU (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑' m : ℕ, if x m ≤ n then (1:ℝ) else 0

/-- `φ' = ∑_{n ≥ 1} u_n 1_{[n,n+1)}`. -/
def altPotDeriv (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n ∧ (n:ℝ) ≤ t ∧ t < n + 1 then altPotU x n else 0

/-- `φ(s) = ∫_0^s φ'(t) dt`. -/
def altPot (x : ℕ → ℝ) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, altPotDeriv x t

/-- Auxiliary integer knot `max(1, ⌈x_m⌉)` at which the `m`-th unit of slope appears. -/
def altPotKnot (x : ℕ → ℝ) (m : ℕ) : ℕ := max 1 ⌈x m⌉₊

variable {x : ℕ → ℝ}

lemma altPotKnot_one_le (x : ℕ → ℝ) (m : ℕ) : (1:ℝ) ≤ altPotKnot x m := by
  exact_mod_cast le_max_left 1 ⌈x m⌉₊

lemma le_altPotKnot (x : ℕ → ℝ) (m : ℕ) : x m ≤ altPotKnot x m :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈x m⌉₊)

lemma altPotKnot_le_iff (x : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (altPotKnot x m : ℝ) ≤ t ↔ 1 ≤ t ∧ x m ≤ ⌊t⌋₊ := by
  constructor
  · intro h
    have h1 : (1:ℝ) ≤ t := (altPotKnot_one_le x m).trans h
    refine ⟨h1, ?_⟩
    have : ⌈x m⌉₊ ≤ ⌊t⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast le_max_right 1 ⌈x m⌉₊) h)
    exact Nat.ceil_le.1 this
  · rintro ⟨h1, h⟩
    have h0 : (0:ℝ) ≤ t := by linarith
    unfold altPotKnot; push_cast
    exact max_le h1 (le_trans (by exact_mod_cast Nat.ceil_le.2 h) (Nat.floor_le h0))

theorem altPotDeriv_eq_floor (x : ℕ → ℝ) (t : ℝ) :
    altPotDeriv x t = if 1 ≤ t then altPotU x ⌊t⌋₊ else 0 := by
  unfold altPotDeriv
  split_ifs with ht
  · have h0 : (0:ℝ) ≤ t := by linarith
    rw [tsum_eq_single ⌊t⌋₊]
    · rw [ite_eq_left ⟨Nat.le_floor (by exact_mod_cast ht), Nat.floor_le h0, Nat.lt_floor_add_one t⟩]
    · intro n hn
      rw [ite_eq_right]
      rintro ⟨-, h1, h2⟩
      exact hn ((Nat.floor_eq_iff h0).2 ⟨h1, h2⟩).symm
  · refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [ite_eq_right]; rintro ⟨h1, h2, -⟩
    exact ht (le_trans (by exact_mod_cast h1) h2)

theorem altPotDeriv_eq_tsum_knots (x : ℕ → ℝ) (t : ℝ) :
    altPotDeriv x t = ∑' m, if (altPotKnot x m : ℝ) ≤ t then (1:ℝ) else 0 := by
  rw [altPotDeriv_eq_floor]
  split_ifs with ht
  · unfold altPotU
    refine tsum_congr fun m => ?_
    simp only [altPotKnot_le_iff x m t, ht, true_and]
  · symm; refine (tsum_congr fun m => ?_).trans tsum_zero
    rw [ite_eq_right]; intro h; exact ht ((altPotKnot_le_iff x m t).1 h).1

lemma altPot_finite (hx : Tendsto x atTop atTop) (s : ℝ) : {m | x m ≤ s}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (eventually_gt_atTop s))
  refine (Set.finite_lt_nat N).subset fun m hm => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_lt] at h hm
  exact (not_lt.2 hm) (hN m h)

theorem altPot_eq_sum (hx : Tendsto x atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    altPot x s = ∑ m ∈ (altPot_finite hx s).toFinset, max (s - altPotKnot x m) 0 := by
  set F := (altPot_finite hx s).toFinset
  have hEq : Set.EqOn (altPotDeriv x)
      (fun t => ∑ m ∈ F, (Set.Ici (altPotKnot x m : ℝ)).indicator (fun _ => (1:ℝ)) t)
      (Set.uIcc 0 s) := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    rw [altPotDeriv_eq_tsum_knots, tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp [Set.indicator]
    · intro m hm
      rw [ite_eq_right]
      simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hm
      intro h; linarith [le_altPotKnot x m, ht.2]
  unfold altPot
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hk := altPotKnot_one_le x m
    rw [intervalIntegral.integral_of_le hs, integral_indicator_const _ measurableSet_Ici,
      smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Ici]
    have : Set.Ici (altPotKnot x m : ℝ) ∩ Set.Ioc 0 s = Set.Icc (altPotKnot x m : ℝ) s := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_real_Icc]
  · intro m _
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (IntegrableOn.indicator (by simp) measurableSet_Ici)

lemma altPot_summable (hx : Tendsto x atTop atTop) (s : ℝ) :
    Summable fun m => max (s - altPotKnot x m) 0 :=
  summable_of_ne_finset_zero (s := (altPot_finite hx s).toFinset) fun m hm => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hm
    exact max_eq_right (by linarith [le_altPotKnot x m])

lemma altPotDeriv_summable (hx : Tendsto x atTop atTop) (t : ℝ) :
    Summable fun m => if (altPotKnot x m : ℝ) ≤ t then (1:ℝ) else 0 :=
  summable_of_ne_finset_zero (s := (altPot_finite hx t).toFinset) fun m hm => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hm
    exact ite_eq_right (by linarith [le_altPotKnot x m])

/-- Closed form: `φ(s) = ∑_m (s - max(1,⌈x_m⌉))_+` for `s ≥ 0`. -/
theorem altPot_eq_tsum (hx : Tendsto x atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    altPot x s = ∑' m, max (s - altPotKnot x m) 0 := by
  rw [altPot_eq_sum hx hs, tsum_eq_sum]
  intro m hm
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hm
  exact max_eq_right (by linarith [le_altPotKnot x m])

theorem altPot_nonneg (hx : Tendsto x atTop atTop) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ altPot x s := by
  rw [altPot_eq_tsum hx hs]; exact tsum_nonneg fun _ => le_max_right _ _

theorem altPot_monotoneOn (hx : Tendsto x atTop atTop) : MonotoneOn (altPot x) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [altPot_eq_tsum hx ha, altPot_eq_tsum hx hb]
  exact Summable.tsum_le_tsum (fun m => max_le_max (by linarith) le_rfl)
    (altPot_summable hx a) (altPot_summable hx b)

theorem altPot_convexOn (hx : Tendsto x atTop atTop) : ConvexOn ℝ (Set.Ici 0) (altPot x) := by
  refine ⟨convex_Ici 0, fun a ha b hb θ η hθ hη hθη => ?_⟩
  simp only [Set.mem_Ici] at ha hb
  simp only [smul_eq_mul]
  have hc : 0 ≤ θ * a + η * b := by positivity
  rw [altPot_eq_tsum hx ha, altPot_eq_tsum hx hb, altPot_eq_tsum hx hc,
    ← (altPot_summable hx a).tsum_mul_left, ← (altPot_summable hx b).tsum_mul_left,
    ← Summable.tsum_add ((altPot_summable hx a).mul_left θ) ((altPot_summable hx b).mul_left η)]
  refine Summable.tsum_le_tsum (fun m => ?_) (altPot_summable hx _)
    (((altPot_summable hx a).mul_left θ).add ((altPot_summable hx b).mul_left η))
  apply max_le
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (a - altPotKnot x m) 0) hθ
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (b - altPotKnot x m) 0) hη
    have : θ * a + η * b - altPotKnot x m = θ * (a - altPotKnot x m) + η * (b - altPotKnot x m) := by
      linear_combination (altPotKnot x m : ℝ) * hθη
    linarith
  · have := le_max_right (a - altPotKnot x m) 0
    have := le_max_right (b - altPotKnot x m) 0
    positivity

/-- `φ ∈ Φ`: `φ(s)/s → +∞`. -/
theorem altPot_superlinear (hx : Tendsto x atTop atTop) :
    Tendsto (fun s => altPot x s / s) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set N : ℕ := ⌈b⌉₊ + 1
  set K : ℝ := ∑ m ∈ Finset.range N, (altPotKnot x m : ℝ)
  filter_upwards [eventually_ge_atTop (max K 1)] with s hs
  have hs0 : 0 < s := by linarith [le_max_right K 1]
  have hsK : K ≤ s := le_trans (le_max_left _ _) hs
  rw [le_div_iff₀ hs0, altPot_eq_tsum hx hs0.le]
  have hN : b + 1 ≤ (N:ℝ) := by simp only [N]; push_cast; linarith [Nat.le_ceil b]
  calc b * s ≤ N * s - K := by nlinarith
    _ = ∑ m ∈ Finset.range N, (s - altPotKnot x m) := by
        simp [Finset.sum_sub_distrib, K]
    _ ≤ ∑ m ∈ Finset.range N, max (s - altPotKnot x m) 0 :=
        Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := (altPot_summable hx s).sum_le_tsum _ (fun _ _ => le_max_right _ _)

/-- "`lim_{n→∞} u_n = +∞`". -/
theorem altPotU_tendsto (hx : Tendsto x atTop atTop) : Tendsto (altPotU x) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set M := ⌈b⌉₊
  set K : ℝ := ∑ m ∈ Finset.range M, |x m|
  filter_upwards [eventually_ge_atTop ⌈K⌉₊] with n hn
  have hs : Summable fun m => if x m ≤ n then (1:ℝ) else 0 :=
    summable_of_ne_finset_zero (s := (altPot_finite hx n).toFinset) fun m hm => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
      simp [hm]
  calc b ≤ M := Nat.le_ceil b
    _ = ∑ m ∈ Finset.range M, (if x m ≤ n then (1:ℝ) else 0) := by
        rw [Finset.sum_congr rfl fun m hm => ite_eq_left ?_]
        · simp
        · have h1 : |x m| ≤ K := Finset.single_le_sum (fun k _ => abs_nonneg (x k)) hm
          have h2 : K ≤ (n:ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hn)
          linarith [le_abs_self (x m)]
    _ ≤ altPotU x n := hs.sum_le_tsum _ (fun m _ => by split_ifs <;> norm_num)

theorem altPot_measurable_abs (hx : Tendsto x atTop atTop) :
    Measurable fun s : ℝ => altPot x |s| := by
  have hm : Monotone fun s : ℝ => altPot x (max s 0) := fun a b hab =>
    altPot_monotoneOn hx (le_max_right a 0 : (0:ℝ) ≤ _) (le_max_right b 0 : (0:ℝ) ≤ _)
      (max_le_max hab le_rfl)
  have : (fun s : ℝ => altPot x |s|) = (fun s : ℝ => altPot x (max s 0)) ∘ (fun s => |s|) := by
    funext s; simp
  rw [this]; exact hm.measurable.comp measurable_abs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The chain `E φ(|X|) ≤ ∑_m E(|X| 1_{|X| ≥ x_m})`, for one variable. -/
theorem altPot_expectation_le_tail_sum (hx : Tendsto x atTop atTop) (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) :
    ∫⁻ ω, ENNReal.ofReal (altPot x |X ω|) ∂P ≤ ∑' m, sourceAbsTail P X (x m) := by
  unfold sourceAbsTail
  rw [← lintegral_tsum (fun m =>
    (hX.enorm.indicator (measurableSet_le measurable_const hX.abs)).aemeasurable)]
  refine lintegral_mono fun ω => ?_
  rw [altPot_eq_tsum hx (abs_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) (altPot_summable hx _)]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases h : x m ≤ |X ω|
  · rw [Set.indicator_of_mem (by exact h), ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal
      (max_le (by linarith [altPotKnot_one_le x m]) (abs_nonneg _))
  · rw [Set.indicator_of_notMem (by exact h),
      max_eq_right (by linarith [le_altPotKnot x m] : |X ω| - altPotKnot x m ≤ 0)]
    simp

lemma altPot_tsum_inv_two_pow_succ : ∑' m : ℕ, (2:ℝ≥0∞)⁻¹ ^ (m + 1) = 1 := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- The chain for the family: if `sup_i E(|X_i| 1_{|X_i| ≥ x_m}) ≤ 2^{-m}` (source `m ≥ 1`),
then `sup_i E φ(|X_i|) ≤ ∑_{m≥1} 2^{-m} = 1`. -/
theorem source_archived_potential_family_bound {ι : Type*} (hx : Tendsto x atTop atTop)
    (P : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (htail : ∀ m : ℕ, ⨆ i, sourceAbsTail P (X i) (x m) ≤ (2:ℝ≥0∞)⁻¹ ^ (m + 1)) :
    (⨆ i, ∫⁻ ω, ENNReal.ofReal (altPot x |X i ω|) ∂P) ≤
        ∑' m, ⨆ i, sourceAbsTail P (X i) (x m) ∧
      ∑' m, (⨆ i, sourceAbsTail P (X i) (x m)) ≤ ∑' m : ℕ, (2:ℝ≥0∞)⁻¹ ^ (m + 1) ∧
      ∑' m : ℕ, (2:ℝ≥0∞)⁻¹ ^ (m + 1) = 1 := by
  refine ⟨iSup_le fun i => (altPot_expectation_le_tail_sum hx P (X i) (hX i)).trans
      (ENNReal.tsum_le_tsum fun m => le_iSup (fun i => sourceAbsTail P (X i) (x m)) i),
    ENNReal.tsum_le_tsum htail, altPot_tsum_inv_two_pow_succ⟩

/-- Choice of `x_m ↗ +∞` "grâce à l'hypothèse" (property (i)), with `x_m ≥ m` (source
indexing) and `sup_i E(|X_i| 1_{|X_i| ≥ x_m}) ≤ 2^{-m}`. -/
theorem source_archived_potential_choice {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ)
    (hui : SourceUIDefinition P X) :
    ∃ x : ℕ → ℝ, Monotone x ∧ Tendsto x atTop atTop ∧ (∀ m : ℕ, (m:ℝ) + 1 ≤ x m) ∧
      ∀ m : ℕ, ⨆ i, sourceAbsTail P (X i) (x m) ≤ (2:ℝ≥0∞)⁻¹ ^ (m + 1) := by
  have hev : ∀ m : ℕ, ∃ R : ℝ, ∀ r ≥ R,
      ⨆ i, sourceAbsTail P (X i) r ≤ (2:ℝ≥0∞)⁻¹ ^ (m + 1) := fun m =>
    eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hui) _
      (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _))
  choose R hR using hev
  set y : ℕ → ℝ := fun m => m + 1 + ∑ k ∈ Finset.range (m + 1), |R k|
  have hy : ∀ m : ℕ, (m:ℝ) + 1 ≤ y m := fun m =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨y, monotone_nat_of_le_succ fun m => ?_, ?_, hy, fun m => hR m _ ?_⟩
  · simp only [y, Finset.sum_range_succ (n := m + 1)]; push_cast
    linarith [abs_nonneg (R (m + 1))]
  · exact tendsto_atTop_mono hy (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · have : |R m| ≤ ∑ k ∈ Finset.range (m + 1), |R k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (R k)) (Finset.self_mem_range_succ m)
    have := le_abs_self (R m)
    simp only [y]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]

/-! ### Corrected companion -/

/-- Corrected polynomial bound: if `x_m ≥ m` (source indexing), then `φ(s) ≤ s²`. -/
theorem source_archived_potential_le_sq (hx : Tendsto x atTop atTop)
    (hxm : ∀ m : ℕ, (m:ℝ) + 1 ≤ x m) {s : ℝ} (hs : 0 ≤ s) : altPot x s ≤ s ^ 2 := by
  rw [altPot_eq_tsum hx hs, tsum_eq_sum (s := Finset.range ⌊s⌋₊)]
  · calc ∑ m ∈ Finset.range ⌊s⌋₊, max (s - altPotKnot x m) 0
          ≤ ∑ m ∈ Finset.range ⌊s⌋₊, s :=
            Finset.sum_le_sum fun m _ => max_le (by linarith [altPotKnot_one_le x m]) hs
      _ = ⌊s⌋₊ * s := by simp
      _ ≤ s * s := mul_le_mul_of_nonneg_right (Nat.floor_le hs) hs
      _ = s ^ 2 := (sq s).symm
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have h1 := Nat.lt_floor_add_one s
    have h2 : (⌊s⌋₊:ℝ) ≤ m := by exact_mod_cast hm
    exact max_eq_right (by linarith [hxm m, le_altPotKnot x m])

/-- Corrected version of the archived construction: under property (i), a sequence
`x_m ↗ +∞` can be chosen so that the archived potential `φ` is nonnegative, increasing, convex,
measurable, in `Φ`, satisfies `φ(s) ≤ s²`, and `sup_i E φ(|X_i|) ≤ 1`. -/
theorem source_archived_potential_corrected {ι : Type*} (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hui : SourceUIDefinition P X) :
    ∃ x : ℕ → ℝ, Monotone x ∧ Tendsto x atTop atTop ∧
      (∀ s, 0 ≤ s → 0 ≤ altPot x s) ∧ MonotoneOn (altPot x) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (altPot x) ∧ Measurable (fun s : ℝ => altPot x |s|) ∧
      Tendsto (fun s => altPot x s / s) atTop atTop ∧
      (∀ s, 0 ≤ s → altPot x s ≤ s ^ 2) ∧
      (⨆ i, ∫⁻ ω, ENNReal.ofReal (altPot x |X i ω|) ∂P) ≤ 1 := by
  obtain ⟨x, hmono, hx, hxm, htail⟩ := source_archived_potential_choice P X hui
  obtain ⟨h1, h2, h3⟩ := source_archived_potential_family_bound hx P X hX htail
  exact ⟨x, hmono, hx, fun s hs => altPot_nonneg hx hs, altPot_monotoneOn hx,
    altPot_convexOn hx, altPot_measurable_abs hx, altPot_superlinear hx,
    fun s hs => source_archived_potential_le_sq hx hxm hs, h1.trans (h2.trans h3.le)⟩

/-! ### Counterexamples to the literal "croissance modérée" claims -/

theorem altPot_eq_zero_of_le_one (hx : Tendsto x atTop atTop) {s : ℝ} (hs : 0 ≤ s)
    (h1 : s ≤ 1) : altPot x s = 0 := by
  rw [altPot_eq_tsum hx hs]
  exact (tsum_congr fun m => max_eq_right (by linarith [altPotKnot_one_le x m])).trans tsum_zero

theorem altPot_pos_of_knot_lt (hx : Tendsto x atTop atTop) {s : ℝ}
    (h : (altPotKnot x 0 : ℝ) < s) : 0 < altPot x s := by
  have hs : 0 ≤ s := by linarith [altPotKnot_one_le x 0]
  rw [altPot_eq_tsum hx hs]
  calc (0:ℝ) < max (s - altPotKnot x 0) 0 := lt_max_of_lt_left (by linarith)
    _ ≤ _ := (altPot_summable hx s).le_tsum 0 (fun _ _ => le_max_right _ _)

lemma altPotKnot_mono (hmono : Monotone x) (m : ℕ) : (altPotKnot x 0 : ℝ) ≤ altPotKnot x m := by
  unfold altPotKnot
  exact_mod_cast max_le_max le_rfl (Nat.ceil_mono (hmono (Nat.zero_le m)))

/-- Counterexample: `φ(1) = 0` for every admissible sequence, so the bound
`φ(x) ≤ C² φ(1) x^{log₂ C}` fails for every `C`. -/
theorem source_archived_potential_polynomial_bound_counterexample
    (hx : Tendsto x atTop atTop) (C : ℝ) :
    altPot x 1 = 0 ∧ ¬ ∀ s ≥ (1:ℝ), altPot x s ≤ C ^ 2 * altPot x 1 * s ^ Real.logb 2 C := by
  have h1 : altPot x 1 = 0 := altPot_eq_zero_of_le_one hx zero_le_one le_rfl
  refine ⟨h1, fun h => ?_⟩
  have hk := altPotKnot_one_le x 0
  have := h (altPotKnot x 0 + 1) (by linarith)
  rw [h1, mul_zero, zero_mul] at this
  linarith [altPot_pos_of_knot_lt hx (show (altPotKnot x 0 : ℝ) < altPotKnot x 0 + 1 by linarith)]

/-- Counterexample: for every `x_m ↗ +∞` and every constant `C`, the doubling
`φ(2x) ≤ C φ(x)` fails (at `x = max(1,⌈x_1⌉)`, where `φ(x) = 0 < φ(2x)`). -/
theorem source_archived_potential_doubling_counterexample (hx : Tendsto x atTop atTop)
    (hmono : Monotone x) (C : ℝ) : ¬ ∀ s ≥ (0:ℝ), altPot x (2 * s) ≤ C * altPot x s := by
  intro h
  set k : ℝ := (altPotKnot x 0 : ℝ) with hkdef
  have hk : 1 ≤ k := altPotKnot_one_le x 0
  have hz : altPot x k = 0 := by
    rw [altPot_eq_tsum hx (by linarith)]
    exact (tsum_congr fun m => max_eq_right (by linarith [altPotKnot_mono hmono m])).trans
      tsum_zero
  have := h k (by linarith)
  rw [hz, mul_zero] at this
  linarith [altPot_pos_of_knot_lt hx (show (altPotKnot x 0 : ℝ) < 2 * k by linarith)]

/-- Counterexample: for every `x_m ↗ +∞` and every `c`, `φ'(2x) ≤ c φ'(x)` fails
(at `x = max(1,⌈x_1⌉)/2`, where `φ'(x) = 0` and `φ'(2x) ≥ 1`). -/
theorem source_archived_potential_derivative_doubling_counterexample
    (hx : Tendsto x atTop atTop) (hmono : Monotone x) (c : ℝ) :
    ¬ ∀ s ≥ (0:ℝ), altPotDeriv x (2 * s) ≤ c * altPotDeriv x s := by
  intro h
  set k : ℝ := (altPotKnot x 0 : ℝ) with hkdef
  have hk : 1 ≤ k := altPotKnot_one_le x 0
  have hz : altPotDeriv x (k / 2) = 0 := by
    rw [altPotDeriv_eq_tsum_knots]
    exact (tsum_congr fun m => ite_eq_right (by linarith [altPotKnot_mono hmono m])).trans
      tsum_zero
  have hpos : 1 ≤ altPotDeriv x k := by
    rw [altPotDeriv_eq_tsum_knots]
    calc (1:ℝ) = if (altPotKnot x 0 : ℝ) ≤ k then (1:ℝ) else 0 := (ite_eq_left le_rfl).symm
      _ ≤ _ := (altPotDeriv_summable hx k).le_tsum 0 (fun _ _ => by split_ifs <;> norm_num)
  have := h (k / 2) (by linarith)
  rw [hz, mul_zero, show 2 * (k / 2) = k by ring] at this
  linarith

/-- Counterexample to `u_{2n} ≤ u_n + ∑_m 1_{n < x_m ≤ 2n} ≤ 2 u_n` for all `n ≥ 1`:
with `x_m = m + 1` (source indexing; `x_m ↗ +∞`, `x_m ≥ m`), `u_1 = 0` while `u_2 = 1`. -/
theorem source_archived_potential_count_doubling_counterexample :
    Monotone (fun m : ℕ => (m:ℝ) + 2) ∧ Tendsto (fun m : ℕ => (m:ℝ) + 2) atTop atTop ∧
      altPotU (fun m : ℕ => (m:ℝ) + 2) 1 = 0 ∧ altPotU (fun m : ℕ => (m:ℝ) + 2) (2 * 1) = 1 ∧
      ¬ ∀ n : ℕ, 1 ≤ n →
        altPotU (fun m : ℕ => (m:ℝ) + 2) (2 * n) ≤ 2 * altPotU (fun m : ℕ => (m:ℝ) + 2) n := by
  have h1 : altPotU (fun m : ℕ => (m:ℝ) + 2) 1 = 0 := by
    unfold altPotU
    refine (tsum_congr fun m => ite_eq_right ?_).trans tsum_zero
    push_cast; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have h2 : altPotU (fun m : ℕ => (m:ℝ) + 2) (2 * 1) = 1 := by
    unfold altPotU
    rw [tsum_eq_single 0]
    · norm_num
    · intro m hm
      refine ite_eq_right ?_
      have : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
      push_cast; linarith
  refine ⟨fun a b hab => by
      have : (a:ℝ) ≤ b := by exact_mod_cast hab
      simp only; linarith,
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop, h1, h2, fun h => ?_⟩
  have := h 1 le_rfl
  rw [h1, h2] at this; norm_num at this

/-! ### The displayed chain, line by line -/

lemma ofReal_altPotU (hx : Tendsto x atTop atTop) (j : ℕ) :
    ENNReal.ofReal (altPotU x j) = ∑' m, if x m ≤ j then (1:ℝ≥0∞) else 0 := by
  have hs : Summable fun m => if x m ≤ j then (1:ℝ) else 0 :=
    summable_of_ne_finset_zero (s := (altPot_finite hx j).toFinset) fun m hm => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
      simp [hm]
  unfold altPotU
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by split_ifs <;> norm_num) hs]
  exact tsum_congr fun m => by split_ifs <;> simp

/-- `1_{[n+1, n+2)}(a)`. -/
def altPotBand (n : ℕ) (a : ℝ) : ℝ≥0∞ := if (n:ℝ) + 1 ≤ a ∧ a < n + 1 + 1 then 1 else 0

/-- `1_{a ≥ n+1}`. -/
def altPotTail (n : ℕ) (a : ℝ) : ℝ≥0∞ := if (n:ℝ) + 1 ≤ a then 1 else 0

/-- Single nonzero term of a series against the bands `1_{[n,n+1)}`, `n ≥ 1`. -/
lemma altPot_tsum_mul_band (f : ℕ → ℝ≥0∞) (a : ℝ) :
    ∑' n : ℕ, f n * altPotBand n a = if 1 ≤ a then f (⌊a⌋₊ - 1) else 0 := by
  unfold altPotBand
  split_ifs with ha
  · have hN : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha)
    rw [tsum_eq_single (⌊a⌋₊ - 1)]
    · have h1 : ((⌊a⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊a⌋₊ := by
        rw [Nat.cast_sub hN]; push_cast; ring
      have hc : ((⌊a⌋₊ - 1 : ℕ) : ℝ) + 1 ≤ a ∧ a < ((⌊a⌋₊ - 1 : ℕ) : ℝ) + 1 + 1 := by
        rw [h1]; exact ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one a⟩
      simp [hc]
    · intro n hn
      have hc : ¬ ((n:ℝ) + 1 ≤ a ∧ a < n + 1 + 1) := by
        rintro ⟨h1, h2⟩
        apply hn
        have : ⌊a⌋₊ = n + 1 :=
          (Nat.floor_eq_iff (by linarith)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
      simp [hc]
  · refine (tsum_congr fun n => ?_).trans tsum_zero
    have hc : ¬ ((n:ℝ) + 1 ≤ a ∧ a < n + 1 + 1) := by
      rintro ⟨h1, -⟩; have := (n.cast_nonneg : (0:ℝ) ≤ n); exact ha (by linarith)
    simp [hc]

lemma altPot_tsum_mul_tail (f : ℕ → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    ∑' n : ℕ, f n * altPotTail n a = ∑ n ∈ Finset.range ⌊a⌋₊, f n := by
  unfold altPotTail
  rw [tsum_eq_sum (s := Finset.range ⌊a⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have : (n:ℝ) + 1 ≤ a := by
      have h := Finset.mem_range.1 hn
      have : ((n + 1 : ℕ) : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast h
      push_cast at this; linarith [Nat.floor_le ha]
    simp [this]
  · intro n hn
    have h : ⌊a⌋₊ ≤ n := by simpa using hn
    have : ¬ ((n:ℝ) + 1 ≤ a) := by
      have : (⌊a⌋₊ : ℝ) ≤ n := by exact_mod_cast h
      linarith [Nat.lt_floor_add_one a]
    simp [this]

/-- Pointwise first inequality: `φ ≤ ∑_{n ≥ 1} (u_1+⋯+u_n) 1_{[n,n+1)}`. -/
lemma altPot_le_G1 (hx : Tendsto x atTop atTop) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (altPot x a) ≤
      ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (altPotU x (j + 1))) * altPotBand n a := by
  rw [altPot_tsum_mul_band]
  split_ifs with ha1
  swap
  · rw [altPot_eq_zero_of_le_one hx ha (by linarith)]; simp
  set N := ⌊a⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast ha1)
  rw [Nat.sub_add_cancel hN]
  simp_rw [ofReal_altPotU hx]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), altPot_eq_tsum hx ha,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) (altPot_summable hx a)]
  refine ENNReal.tsum_le_tsum fun m => ?_
  set k := altPotKnot x m with hkdef
  by_cases hk : (k:ℝ) ≤ a
  · have hkN : k ≤ N := Nat.le_floor hk
    have hk1 : 1 ≤ k := le_max_left _ _
    calc ENNReal.ofReal (max (a - k) 0) ≤ ((N - (k - 1) : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          refine max_le ?_ (Nat.cast_nonneg _)
          rw [Nat.cast_sub (by omega), Nat.cast_sub hk1]
          push_cast; linarith [Nat.lt_floor_add_one a]
      _ = ∑ j ∈ Finset.Ico (k - 1) N, (1:ℝ≥0∞) := by simp
      _ ≤ ∑ j ∈ Finset.Ico (k - 1) N, (if x m ≤ ((j + 1 : ℕ) : ℝ) then (1:ℝ≥0∞) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_Ico.1 hj
          have : x m ≤ ((j + 1 : ℕ) : ℝ) :=
            (le_altPotKnot x m).trans (by exact_mod_cast (by omega : k ≤ j + 1))
          push_cast at this
          simp [this]
      _ ≤ _ := Finset.sum_le_sum_of_subset (by
          intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
  · rw [max_eq_right (by linarith)]; simp

lemma altPot_G1_eq_G2 {a : ℝ} (ha : 0 ≤ a) (U : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), U (j + 1)) * altPotBand n a =
      ∑' n : ℕ, U (n + 1) * altPotTail n a := by
  rw [altPot_tsum_mul_band, altPot_tsum_mul_tail _ ha]
  split_ifs with ha1
  · have hN : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
    rw [Nat.sub_add_cancel hN]
  · have : ⌊a⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    simp [this]

lemma altPot_G2_eq_G3 (hx : Tendsto x atTop atTop) (a : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (altPotU x (n + 1)) * altPotTail n a =
      ∑' m, ∑' n : ℕ, if x m ≤ (n:ℝ) + 1 then altPotTail n a else 0 := by
  simp_rw [ofReal_altPotU hx, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => tsum_congr fun n => ?_
  push_cast
  split_ifs <;> simp

lemma altPot_G3_le_G4 {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then altPotTail n a else 0) ≤
      ∑' n : ℕ, if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) * altPotBand n a else 0 := by
  have e1 : (fun n : ℕ => if x m ≤ (n:ℝ) + 1 then altPotTail n a else 0) =
      fun n : ℕ => (if x m ≤ (n:ℝ) + 1 then (1:ℝ≥0∞) else 0) * altPotTail n a := by
    funext n; split_ifs <;> simp
  have e2 : (fun n : ℕ => if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) * altPotBand n a else 0) =
      fun n : ℕ => (if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) else 0) * altPotBand n a := by
    funext n; split_ifs <;> simp
  rw [e1, e2, altPot_tsum_mul_tail _ ha, altPot_tsum_mul_band]
  by_cases ha1 : 1 ≤ a
  · rw [ite_eq_left ha1]
    obtain ⟨M, hM⟩ : ∃ M, ⌊a⌋₊ = M + 1 := ⟨⌊a⌋₊ - 1, by
      have : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
      omega⟩
    rw [hM, show M + 1 - 1 = M by omega]
    by_cases hxm : x m ≤ (M:ℝ) + 1
    · rw [ite_eq_left hxm]
      calc ∑ n ∈ Finset.range (M + 1), (if x m ≤ (n:ℝ) + 1 then (1:ℝ≥0∞) else 0)
            ≤ ∑ n ∈ Finset.range (M + 1), (1:ℝ≥0∞) :=
              Finset.sum_le_sum fun n _ => by split_ifs <;> simp
        _ = (M:ℝ≥0∞) + 1 := by simp
    · rw [ite_eq_right hxm]
      refine le_of_eq (Finset.sum_eq_zero fun n hn => ?_)
      have : (n:ℝ) + 1 ≤ (M:ℝ) + 1 := by
        have := Finset.mem_range.1 hn
        have : (n:ℝ) ≤ M := by exact_mod_cast (by omega : n ≤ M)
        linarith
      exact ite_eq_right (by linarith)
  · rw [ite_eq_right ha1]
    have : ⌊a⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    simp [this]

lemma altPot_G4_le_G5 {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) * altPotBand n a else 0) ≤
      if x m ≤ a then ENNReal.ofReal a else 0 := by
  have e2 : (fun n : ℕ => if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) * altPotBand n a else 0) =
      fun n : ℕ => (if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) else 0) * altPotBand n a := by
    funext n; split_ifs <;> simp
  rw [e2, altPot_tsum_mul_band]
  by_cases ha1 : 1 ≤ a
  · rw [ite_eq_left ha1]
    obtain ⟨M, hM⟩ : ∃ M, ⌊a⌋₊ = M + 1 := ⟨⌊a⌋₊ - 1, by
      have : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
      omega⟩
    rw [hM, show M + 1 - 1 = M by omega]
    have hMa : (M:ℝ) + 1 ≤ a := by
      have := Nat.floor_le ha; rw [hM] at this; push_cast at this; linarith
    by_cases hxm : x m ≤ (M:ℝ) + 1
    · rw [ite_eq_left hxm, ite_eq_left (hxm.trans hMa), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal hMa
    · rw [ite_eq_right hxm]; exact zero_le
  · rw [ite_eq_right ha1]; exact zero_le

section chain
variable {Ω : Type*} [MeasurableSpace Ω]

lemma altPot_measurableSet_band (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    MeasurableSet {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} :=
  (measurableSet_le measurable_const hX.abs).inter (measurableSet_lt hX.abs measurable_const)

lemma altPot_measurableSet_tail (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    MeasurableSet {ω | (n:ℝ) + 1 ≤ |X ω|} := measurableSet_le measurable_const hX.abs

lemma altPot_measurable_band (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    Measurable fun ω => altPotBand n |X ω| := by
  unfold altPotBand; exact Measurable.ite (altPot_measurableSet_band X hX n) measurable_const measurable_const

lemma altPot_measurable_tail (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    Measurable fun ω => altPotTail n |X ω| := by
  unfold altPotTail; exact Measurable.ite (altPot_measurableSet_tail X hX n) measurable_const measurable_const

lemma altPot_lintegral_band (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    ∫⁻ ω, altPotBand n |X ω| ∂P = P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} := by
  rw [← lintegral_indicator_one (altPot_measurableSet_band X hX n)]
  congr 1; funext ω; simp [altPotBand, Set.indicator_apply]

lemma altPot_lintegral_tail (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (n : ℕ) :
    ∫⁻ ω, altPotTail n |X ω| ∂P = P {ω | (n:ℝ) + 1 ≤ |X ω|} := by
  rw [← lintegral_indicator_one (altPot_measurableSet_tail X hX n)]
  congr 1

/-- The displayed chain of the archived proof, line by line, for one variable `X = X_i`
(source index `n ≥ 1` is `n + 1` here, `n : ℕ`):
`E φ(|X|) ≤ ∑_{n≥1} (u_1+⋯+u_n) P(n ≤ |X| < n+1) = ∑_{n≥1} u_n P(|X| ≥ n)
 = ∑_m ∑_{n ≥ x_m} P(|X| ≥ n) ≤ ∑_m ∑_{n ≥ x_m} n P(n ≤ |X| < n+1)
 ≤ ∑_m E(|X| 1_{|X| ≥ x_m})`. -/
theorem source_archived_potential_chain (hx : Tendsto x atTop atTop) (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) :
    ∫⁻ ω, ENNReal.ofReal (altPot x |X ω|) ∂P ≤
        ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (altPotU x (j + 1))) *
          P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} ∧
    ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (altPotU x (j + 1))) *
          P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} =
        ∑' n : ℕ, ENNReal.ofReal (altPotU x (n + 1)) * P {ω | (n:ℝ) + 1 ≤ |X ω|} ∧
    ∑' n : ℕ, ENNReal.ofReal (altPotU x (n + 1)) * P {ω | (n:ℝ) + 1 ≤ |X ω|} =
        ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then P {ω | (n:ℝ) + 1 ≤ |X ω|} else 0) ∧
    ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then P {ω | (n:ℝ) + 1 ≤ |X ω|} else 0) ≤
        ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then
          ((n:ℝ≥0∞) + 1) * P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} else 0) ∧
    ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then
          ((n:ℝ≥0∞) + 1) * P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} else 0) ≤
        ∑' m, sourceAbsTail P X (x m) := by
  have hL1 : ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (altPotU x (j + 1))) *
        P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} =
      ∫⁻ ω, ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (altPotU x (j + 1))) *
        altPotBand n |X ω| ∂P := by
    rw [lintegral_tsum fun n => ((altPot_measurable_band X hX n).const_mul _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ (altPot_measurable_band X hX n), altPot_lintegral_band P X hX]
  have hL2 : ∑' n : ℕ, ENNReal.ofReal (altPotU x (n + 1)) * P {ω | (n:ℝ) + 1 ≤ |X ω|} =
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (altPotU x (n + 1)) * altPotTail n |X ω| ∂P := by
    rw [lintegral_tsum fun n => ((altPot_measurable_tail X hX n).const_mul _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ (altPot_measurable_tail X hX n), altPot_lintegral_tail P X hX]
  have hm3 : ∀ (m n : ℕ), Measurable fun ω =>
      (if x m ≤ (n:ℝ) + 1 then altPotTail n |X ω| else 0) := fun m n => by
    split_ifs
    · exact altPot_measurable_tail X hX n
    · exact measurable_const
  have hm4 : ∀ (m n : ℕ), Measurable fun ω =>
      (if x m ≤ (n:ℝ) + 1 then ((n:ℝ≥0∞) + 1) * altPotBand n |X ω| else 0) := fun m n => by
    split_ifs
    · exact (altPot_measurable_band X hX n).const_mul _
    · exact measurable_const
  have hL3 : ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then P {ω | (n:ℝ) + 1 ≤ |X ω|} else 0) =
      ∫⁻ ω, ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then altPotTail n |X ω| else 0) ∂P := by
    rw [lintegral_tsum fun m => (Measurable.tsum fun n => hm3 m n).aemeasurable]
    refine tsum_congr fun m => ?_
    rw [lintegral_tsum fun n => (hm3 m n).aemeasurable]
    refine tsum_congr fun n => ?_
    split_ifs
    · rw [altPot_lintegral_tail P X hX]
    · simp
  have hL4 : ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then
          ((n:ℝ≥0∞) + 1) * P {ω | (n:ℝ) + 1 ≤ |X ω| ∧ |X ω| < n + 1 + 1} else 0) =
      ∫⁻ ω, ∑' m, ∑' n : ℕ, (if x m ≤ (n:ℝ) + 1 then
          ((n:ℝ≥0∞) + 1) * altPotBand n |X ω| else 0) ∂P := by
    rw [lintegral_tsum fun m => (Measurable.tsum fun n => hm4 m n).aemeasurable]
    refine tsum_congr fun m => ?_
    rw [lintegral_tsum fun n => (hm4 m n).aemeasurable]
    refine tsum_congr fun n => ?_
    split_ifs
    · rw [lintegral_const_mul _ (altPot_measurable_band X hX n), altPot_lintegral_band P X hX]
    · simp
  have hL5 : ∑' m, sourceAbsTail P X (x m) =
      ∫⁻ ω, ∑' m, (if x m ≤ |X ω| then ENNReal.ofReal |X ω| else 0) ∂P := by
    unfold sourceAbsTail
    rw [← lintegral_tsum (fun m =>
      (hX.enorm.indicator (measurableSet_le measurable_const hX.abs)).aemeasurable)]
    refine lintegral_congr fun ω => tsum_congr fun m => ?_
    by_cases h : x m ≤ |X ω|
    · rw [Set.indicator_of_mem (by exact h), ← ofReal_norm, Real.norm_eq_abs, ite_eq_left h]
    · rw [Set.indicator_of_notMem (by exact h), ite_eq_right h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL1]; exact lintegral_mono fun ω => altPot_le_G1 hx (abs_nonneg _)
  · rw [hL1, hL2]
    exact lintegral_congr fun ω => altPot_G1_eq_G2 (abs_nonneg _) (fun n => ENNReal.ofReal (altPotU x n))
  · rw [hL2, hL3]
    exact lintegral_congr fun ω => altPot_G2_eq_G3 hx _
  · rw [hL3, hL4]
    exact lintegral_mono fun ω => ENNReal.tsum_le_tsum fun m => altPot_G3_le_G4 (abs_nonneg _) m
  · rw [hL4, hL5]
    exact lintegral_mono fun ω => ENNReal.tsum_le_tsum fun m => altPot_G4_le_G5 (abs_nonneg _) m

end chain

/-- "On a `φ ∈ Φ` car `lim u_n = +∞`" and "La fonction `φ` est croissante et convexe":
for any `x_m → +∞`, `u_n → +∞`, `φ ≥ 0` on `ℝ_+`, `φ` is increasing and convex on `ℝ_+`,
measurable, and `φ(x)/x → +∞`. -/
theorem source_archived_potential_in_Phi (hx : Tendsto x atTop atTop) :
    Tendsto (altPotU x) atTop atTop ∧ (∀ s, 0 ≤ s → 0 ≤ altPot x s) ∧
      MonotoneOn (altPot x) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (altPot x) ∧
      Measurable (fun s : ℝ => altPot x |s|) ∧ Tendsto (fun s => altPot x s / s) atTop atTop :=
  ⟨altPotU_tendsto hx, fun _ hs => altPot_nonneg hx hs, altPot_monotoneOn hx,
    altPot_convexOn hx, altPot_measurable_abs hx, altPot_superlinear hx⟩

end ProSto.Basics
