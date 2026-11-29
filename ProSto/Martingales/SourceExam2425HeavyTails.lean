import ProSto.Martingales.SourceFairWalkStoppedNonUI
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.PSeries

/-!
# Partiel ProSto 2024-2025, exercise 1: heavy tails in the simple random walk

Source: `partiel-prosto-2024-2025.tex`, exercise "Phénomènes à queues lourdes dans la marche
aléatoire simple" (lines 117-132) and its solution (lines 316-375).

Model: `ξ : ℕ → Ω → ℝ` i.i.d. with law `(δ_1 + δ_{-1})/2` on the original probability space,
`S_n = ξ_0 + ⋯ + ξ_{n-1}` (zero-indexed increments, `S_0 = 0`), and for `a ∈ ℤ`
`T_a = inf {n ∈ ℕ : S_n = a}` (`= ⊤` if the level is never hit), see `exam2425HitTime`.
Expectations of `[0,∞]`-valued variables are lower Lebesgue integrals (`∫⁻`), so the
statements `E(·) = ∞` are not junk values.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The source hitting time `T_a := inf {n ∈ ℕ : S_n = a}` (value `⊤` if never hit). -/
def exam2425HitTime (S : ℕ → Ω → ℝ) (a : ℤ) : Ω → WithTop ℕ :=
  hittingAfter S {(a : ℝ)} 0

/-- `max_{0 ≤ n ≤ T} |S_n|`, valued in `[0,∞]`. -/
def exam2425MaxAbsUpTo (S : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ (_ : (n : WithTop ℕ) ≤ T ω), ENNReal.ofReal |S n ω|

omit m in
theorem exam2425_withTop_eq_of_le_iff {x y : WithTop ℕ}
    (h : ∀ n : ℕ, x ≤ n ↔ y ≤ n) : x = y := by
  apply le_antisymm
  · induction y using WithTop.recTopCoe with
    | top => exact le_top
    | coe k => exact (h k).2 le_rfl
  · induction x using WithTop.recTopCoe with
    | top => exact le_top
    | coe k => exact (h k).1 le_rfl

omit m in
theorem exam2425_min_hit_eq (S : ℕ → Ω → ℝ) (hS0 : ∀ ω, S 0 ω = 0) (x y : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (ω : Ω) :
    min (hittingAfter S {x} 0 ω) (hittingAfter S {y} 0 ω) = hittingAfter S {x, y} 1 ω := by
  apply exam2425_withTop_eq_of_le_iff
  intro n
  rw [min_le_iff, Nat.cast_withTop, hittingAfter_le_iff, hittingAfter_le_iff, hittingAfter_le_iff]
  constructor
  · rintro (⟨j, hj, hjs⟩ | ⟨j, hj, hjs⟩)
    · have : j ≠ 0 := by rintro rfl; simp [hS0] at hjs; exact hx hjs.symm
      exact ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr this, hj.2⟩, by simp_all⟩
    · have : j ≠ 0 := by rintro rfl; simp [hS0] at hjs; exact hy hjs.symm
      exact ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr this, hj.2⟩, by simp_all⟩
  · rintro ⟨j, hj, hjs⟩
    rcases hjs with h | h
    · exact Or.inl ⟨j, ⟨Nat.zero_le _, hj.2⟩, h⟩
    · exact Or.inr ⟨j, ⟨Nat.zero_le _, hj.2⟩, h⟩

theorem exam2425_bernoulli_law {P : Measure Ω} (ξ : ℕ → Ω → ℝ)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) :
    ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 (-1) (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) P :=
  fun k => by rw [bernoulli_half_eq_simpleWalkSymmetricIncrementLaw]; exact hl k

/-- Core two-barrier facts for natural barriers `-a < 0 < b`. -/
theorem exam2425_two_barrier_core (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := fun ω => min (exam2425HitTime S (-(a:ℤ)) ω) (exam2425HitTime S (b:ℤ) ω)
    let X := stoppedValue S T
    (∀ ω, T ω = hittingAfter S {-(a:ℝ), (b:ℝ)} 1 ω) ∧
    (∀ᵐ ω ∂P, T ω ≠ ⊤ ∧ (X ω = -(a:ℝ) ∨ X ω = b)) ∧
    (∫ ω, X ω ∂P) = 0 ∧
    (∫ ω, X ω ∂P) = -(a:ℝ) * P.real {ω | X ω = -(a:ℝ)} + b * P.real {ω | X ω = b} ∧
    P.real {ω | X ω = -(a:ℝ)} + P.real {ω | X ω = b} = 1 ∧
    P.real {ω | X ω = b} = (a:ℝ) / (a + b) ∧
    P.real {ω | X ω = -(a:ℝ)} = (b:ℝ) / (a + b) := by
  intro S T X
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlB := exam2425_bernoulli_law ξ hl
  have hTeq : ∀ ω, T ω = hittingAfter S {-(a:ℝ), (b:ℝ)} 1 ω := fun ω => by
    have := exam2425_min_hit_eq S (fun ω => by simp [S]) (-(a:ℝ)) b
      (by have : (0:ℝ) < a := by exact_mod_cast ha
          linarith) (by exact_mod_cast hb.ne') ω
    simpa [T, exam2425HitTime] using this
  have hT' : T = hittingAfter S {-(a:ℝ), (b:ℝ)} 1 := funext hTeq
  obtain ⟨_, hfa, _⟩ := source_ruin_geometric_exit_time P ξ hm hi p (by norm_num [p]) hlB a b ha hb
  obtain ⟨_, _, _, h0, hfirst, _, _, hsum, hpu, _⟩ :=
    source_ruin_fair_probability_and_duration P ξ hm hi p (by norm_num [p]) hlB a b ha hb
  have hX : X = stoppedValue (simpleWalkPath ξ) (hittingAfter (simpleWalkPath ξ) {-(a:ℝ), (b:ℝ)} 1) := by
    simp only [X, hT']; rfl
  rw [hX]
  have hpos : (0:ℝ) < a + b := by positivity
  refine ⟨hTeq, hfa.mono fun ω h => ⟨by rw [hTeq]; exact h.2.1, h.2.2⟩, h0, hfirst, hsum, hpu, ?_⟩
  have : (b:ℝ) / (a + b) = 1 - (a:ℝ) / (a + b) := by field_simp; ring
  rw [this, ← hpu]; linarith


omit m in
@[simp] theorem exam2425_untopA_coe (n : ℕ) : (WithTop.some n).untopA = n := rfl

/-- Pathwise bound of the walk stopped at the exit of `]-a,b[`. -/
theorem exam2425_stopped_bound (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := hittingAfter S {-(a:ℝ), (b:ℝ)} 1
    ∀ᵐ ω ∂P, ∀ n, -(a:ℝ) ≤ stoppedProcess S T n ω ∧ stoppedProcess S T n ω ≤ b := by
  intro S T
  have hs : ∀ᵐ ω ∂P, ∀ n, ξ n ω = 1 ∨ ξ n ω = -1 := ae_all_iff.mpr fun n =>
    (simpleWalk_increment_law_properties _ (hl n)).1.mono fun ω h => h.symm
  filter_upwards [hs] with ω hω n
  have hb' := (source_ruin_walk_until_exit ξ a b ha hb ω hω).1
  have h0a : (0:ℝ) ≤ a := by positivity
  have h0b : (0:ℝ) ≤ b := by positivity
  by_cases hn : (WithTop.some n) < T ω
  · have hmin : min (WithTop.some n) (T ω) = WithTop.some n := min_eq_left hn.le
    have hb'' := hb' n (by rw [Nat.cast_withTop]; exact hn)
    simp only [stoppedProcess, hmin, exam2425_untopA_coe]
    exact ⟨hb''.1.le, hb''.2.le⟩
  · rw [not_lt] at hn
    have hne : T ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hn
    have hmin : min (WithTop.some n) (T ω) = T ω := min_eq_right hn
    have hmem := hittingAfter_mem_set_of_ne_top (u := S) (s := {-(a:ℝ), (b:ℝ)}) (n := 1) hne
    simp only [stoppedProcess, hmin]
    change S (T ω).untopA ω ∈ _ at hmem
    rcases hmem with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · rw [mem_singleton_iff] at h; rw [h]
      exact ⟨by linarith, le_rfl⟩

/-- Exercise 1, question 1 (partiel 2024-2025, lines 124-125): for integers `a < 0 < b`,
`T_a ∧ T_b < ∞` a.s. and `P(S_{T_a ∧ T_b} = b) = -a/(b-a)`. -/
theorem source_exam2425_heavytail_exit_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (a b : ℤ) (ha : a < 0) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := fun ω => min (exam2425HitTime S a ω) (exam2425HitTime S b ω)
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ P.real {ω | stoppedValue S T ω = b} = (-a : ℝ) / (b - a) := by
  intro S T
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = -(a' : ℤ) := ⟨(-a).toNat, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = (b' : ℤ) := ⟨b.toNat, by omega⟩
  have ha' : 0 < a' := by omega
  have hb' : 0 < b' := by omega
  obtain ⟨_, hfa, _, _, _, hpu, _⟩ := exam2425_two_barrier_core P ξ hm hi hl a' b' ha' hb'
  refine ⟨hfa.mono fun ω h => h.1, ?_⟩
  push_cast
  exact hpu.trans (by ring)

/-- Exercise 1, solution of question 1 (lines 318-324): `T_{a,b} = T_a ∧ T_b` is a stopping
time, finite a.s.; the stopped walk is bounded by `max(-a,b)`; Doob's stopping theorem gives
`0 = E(S_0) = E(S_T) = a P(S_T=a) + b P(S_T=b)`; `P(S_T=a) + P(S_T=b) = 1`; hence the formula. -/
theorem source_exam2425_heavytail_exit_doob (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (a b : ℤ) (ha : a < 0) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable ξ hm n).stronglyMeasurable)
    let T := fun ω => min (exam2425HitTime S a ω) (exam2425HitTime S b ω)
    let X := stoppedValue S T
    IsStoppingTime F T ∧ (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧
    (∀ᵐ ω ∂P, ∀ n, |stoppedProcess S T n ω| ≤ max (-(a:ℝ)) b) ∧
    (∫ ω, S 0 ω ∂P) = 0 ∧ (∫ ω, X ω ∂P) = 0 ∧
    (∫ ω, X ω ∂P) = a * P.real {ω | X ω = a} + b * P.real {ω | X ω = b} ∧
    P.real {ω | X ω = a} + P.real {ω | X ω = b} = 1 ∧
    P.real {ω | X ω = b} = (-a : ℝ) / (b - a) := by
  intro S F T X
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = -(a' : ℤ) := ⟨(-a).toNat, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = (b' : ℤ) := ⟨b.toNat, by omega⟩
  have ha' : 0 < a' := by omega
  have hb' : 0 < b' := by omega
  obtain ⟨hTeq, hfa, h0, hfirst, hsum, hpu, _⟩ := exam2425_two_barrier_core P ξ hm hi hl a' b' ha' hb'
  have hT' : T = hittingAfter S {-(a':ℝ), (b':ℝ)} 1 := funext hTeq
  have hST := (source_ruin_walk_and_barriers ξ hm a' b' ha' hb').2.2.2.2.2.1
  have hbd := exam2425_stopped_bound P ξ hl a' b' ha' hb'
  refine ⟨?_, hfa.mono fun ω h => h.1, ?_, by simp [S], ?_, ?_, ?_, ?_⟩
  · rw [hT']; exact hST
  · rw [hT']
    filter_upwards [hbd] with ω hω n
    rw [abs_le]; push_cast; rw [neg_neg]
    constructor
    · have := (hω n).1; have : (b':ℝ) ≤ max (a':ℝ) b' := le_max_right _ _
      have : (a':ℝ) ≤ max (a':ℝ) b' := le_max_left _ _
      linarith
    · have := (hω n).2; have : (b':ℝ) ≤ max (a':ℝ) b' := le_max_right _ _
      linarith
  · exact h0
  · push_cast; exact hfirst
  · push_cast; exact hsum
  · push_cast; exact hpu.trans (by ring)


omit m in
theorem exam2425_hit_value {S : ℕ → Ω → ℝ} {a : ℤ} {ω : Ω} (h : exam2425HitTime S a ω ≠ ⊤) :
    S (exam2425HitTime S a ω).untopA ω = a :=
  hittingAfter_mem_set_of_ne_top (u := S) (s := {(a:ℝ)}) (n := 0) h

omit m in
/-- Pathwise: if `T_a ∧ T_b < ∞` and `S_{T_a ∧ T_b} = b` with `a ≠ b`, then `T_b < ∞`. -/
theorem exam2425_min_value_inclusion (S : ℕ → Ω → ℝ) (a b : ℤ) (hab : a ≠ b) (ω : Ω)
    (hT : min (exam2425HitTime S a ω) (exam2425HitTime S b ω) ≠ ⊤)
    (hX : stoppedValue S (fun ω => min (exam2425HitTime S a ω) (exam2425HitTime S b ω)) ω = b) :
    exam2425HitTime S b ω ≠ ⊤ := by
  intro hb
  rw [hb, min_top_right] at hT
  have hv := exam2425_hit_value hT
  simp only [stoppedValue, hb, min_top_right] at hX
  rw [hv] at hX
  exact hab (by exact_mod_cast hX)

omit m in
/-- If `T_b = ∞` and `T_a ∧ T_b < ∞` then `S_{T_a ∧ T_b} = a`. -/
theorem exam2425_min_value_of_top (S : ℕ → Ω → ℝ) (a b : ℤ) (ω : Ω)
    (hT : min (exam2425HitTime S a ω) (exam2425HitTime S b ω) ≠ ⊤)
    (hb : exam2425HitTime S b ω = ⊤) :
    stoppedValue S (fun ω => min (exam2425HitTime S a ω) (exam2425HitTime S b ω)) ω = a := by
  rw [hb, min_top_right] at hT
  simp only [stoppedValue, hb, min_top_right]
  exact exam2425_hit_value hT

/-- Exercise 1, question 2 (line 126): for every integer `b > 0`, `T_b < ∞` a.s. -/
theorem source_exam2425_heavytail_hit_finite (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    ∀ᵐ ω ∂P, exam2425HitTime (simpleWalkPath ξ) b ω ≠ ⊤ := by
  set S := simpleWalkPath ξ
  obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = (b' : ℤ) := ⟨b.toNat, by omega⟩
  have hb' : 0 < b' := by omega
  have hle (a : ℕ) (ha : 0 < a) :
      P {ω | exam2425HitTime S b' ω = ⊤} ≤ ENNReal.ofReal ((b':ℝ) / (a + b')) := by
    obtain ⟨_, hfa, _, _, _, _, hpl⟩ := exam2425_two_barrier_core P ξ hm hi hl a b' ha hb'
    have hsub : {ω | exam2425HitTime S b' ω = ⊤} ≤ᵐ[P]
        {ω | stoppedValue S (fun ω => min (exam2425HitTime S (-(a:ℤ)) ω)
          (exam2425HitTime S (b':ℤ) ω)) ω = -(a:ℝ)} := by
      filter_upwards [hfa] with ω hω htop
      have := exam2425_min_value_of_top S (-(a:ℤ)) b' ω hω.1 htop
      simpa using this
    calc _ ≤ _ := measure_mono_ae hsub
      _ = ENNReal.ofReal (P.real _) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ = _ := by rw [hpl]
  have ht : Tendsto (fun a : ℕ => ENNReal.ofReal ((b':ℝ) / (a + b'))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun a : ℕ => (a:ℝ) + b') atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (b':ℝ)
  have h0 : P {ω | exam2425HitTime S b' ω = ⊤} = 0 := by
    refine le_antisymm (ge_of_tendsto' (ht.comp (tendsto_add_atTop_nat 1)) fun a => ?_) (zero_le)
    exact hle (a+1) (Nat.succ_pos a)
  rw [ae_iff]; simpa using h0

/-- Exercise 1, solution of question 2 (lines 325-327): `{S_{T_a∧T_b} = b} ⊂ {T_b < ∞}`
(on `{T_a ∧ T_b < ∞}`, which has probability one), and `P(S_{T_a∧T_b}=b) = -a/(b-a) → 1`
as `a → -∞`. -/
theorem source_exam2425_heavytail_hit_finite_proof (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := fun (a : ℤ) ω => min (exam2425HitTime S a ω) (exam2425HitTime S b ω)
    (∀ a : ℤ, a < 0 → (∀ᵐ ω ∂P, T a ω ≠ ⊤) ∧
      ∀ ω, T a ω ≠ ⊤ → stoppedValue S (T a) ω = b → exam2425HitTime S b ω ≠ ⊤) ∧
    (∀ a : ℤ, a < 0 → P.real {ω | stoppedValue S (T a) ω = b} = (-a : ℝ) / (b - a)) ∧
    Tendsto (fun a : ℤ => (-a : ℝ) / (b - a)) atBot (𝓝 1) ∧
    ∀ᵐ ω ∂P, exam2425HitTime S b ω ≠ ⊤ := by
  intro S T
  refine ⟨fun a ha => ⟨(source_exam2425_heavytail_exit_probability P ξ hm hi hl a b ha hb).1,
      fun ω h1 h2 => exam2425_min_value_inclusion S a b (by omega) ω h1 h2⟩,
    fun a ha => (source_exam2425_heavytail_exit_probability P ξ hm hi hl a b ha hb).2, ?_,
    source_exam2425_heavytail_hit_finite P ξ hm hi hl b hb⟩
  have h1 : Tendsto (fun a : ℤ => ((b:ℝ) - a)) atBot atTop := by
    have : Tendsto (fun a : ℤ => (-(a:ℝ))) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
    exact (tendsto_atTop_add_const_left _ (b:ℝ) this).congr fun a => by ring
  have h2 : Tendsto (fun a : ℤ => 1 - (b:ℝ) / (b - a)) atBot (𝓝 (1 - (b:ℝ) * 0)) :=
    tendsto_const_nhds.sub (by simpa [div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul (b:ℝ))
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℤ)] with a ha
  have : (0:ℝ) < b - a := by
    have : (a:ℝ) < 0 := by exact_mod_cast ha
    have : (0:ℝ) < b := by exact_mod_cast hb
    linarith
  field_simp; ring


theorem exam2425_hit_isStoppingTime (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (a : ℤ) :
    IsStoppingTime (Filtration.natural (simpleWalkPath ξ)
      (fun n => (simpleWalkPath_measurable ξ hm n).stronglyMeasurable))
      (exam2425HitTime (simpleWalkPath ξ) a) :=
  (Filtration.stronglyAdapted_natural _).adapted.isStoppingTime_hittingAfter
    (measurableSet_singleton _)

theorem exam2425_measurableSet_hit_ge (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (a : ℤ)
    (n : ℕ) : MeasurableSet {ω | (WithTop.some n) ≤ exam2425HitTime (simpleWalkPath ξ) a ω} :=
  (Filtration.le _ n) _ ((exam2425_hit_isStoppingTime ξ hm a).measurableSet_ge n)

theorem exam2425_maxAbs_measurable (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (a : ℤ) :
    Measurable (exam2425MaxAbsUpTo (simpleWalkPath ξ) (exam2425HitTime (simpleWalkPath ξ) a)) := by
  classical
  have : exam2425MaxAbsUpTo (simpleWalkPath ξ) (exam2425HitTime (simpleWalkPath ξ) a) =
      fun ω => ⨆ n : ℕ, {ω | (WithTop.some n) ≤ exam2425HitTime (simpleWalkPath ξ) a ω}.indicator
        (fun ω => ENNReal.ofReal |simpleWalkPath ξ n ω|) ω := by
    funext ω
    simp only [exam2425MaxAbsUpTo, iSup_eq_if, indicator, mem_ofPred_eq]
    rfl
  rw [this]
  exact Measurable.iSup fun n => (((simpleWalkPath_measurable ξ hm n).abs).ennreal_ofReal).indicator
    (exam2425_measurableSet_hit_ge ξ hm a n)

omit m in
/-- For any `[0,∞]`-valued `X`, `∑_{r ≥ 0} 1_{X ≥ r+1} ≤ X` pointwise. -/
theorem exam2425_tsum_indicator_le (x : ℝ≥0∞) :
    (∑' r : ℕ, if ((r:ℝ≥0∞) + 1 ≤ x) then (1:ℝ≥0∞) else 0) ≤ x := by
  classical
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have key : ∀ N : ℕ, (∑ r ∈ Finset.range N, if ((r:ℝ≥0∞) + 1 ≤ x) then (1:ℝ≥0∞) else 0) ≤ N ∧
      (∑ r ∈ Finset.range N, if ((r:ℝ≥0∞) + 1 ≤ x) then (1:ℝ≥0∞) else 0) ≤ x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases h : (N:ℝ≥0∞) + 1 ≤ x
      · simp only [h, ite_true]
        have h1 : (∑ r ∈ Finset.range N, if ((r:ℝ≥0∞) + 1 ≤ x) then (1:ℝ≥0∞) else 0) + 1 ≤ N + 1 :=
          add_le_add ih.1 le_rfl
        push_cast
        exact ⟨h1, h1.trans h⟩
      · simp only [h, ite_false, add_zero]
        exact ⟨ih.1.trans (by exact_mod_cast Nat.le_succ N), ih.2⟩
  exact (key N).2

/-- `∑_{r ≥ 0} P(X ≥ r+1) ≤ E(X)` for a measurable `[0,∞]`-valued `X`. -/
theorem exam2425_tsum_tail_le_lintegral (P : Measure Ω) (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    (∑' r : ℕ, P {ω | (r:ℝ≥0∞) + 1 ≤ X ω}) ≤ ∫⁻ ω, X ω ∂P := by
  classical
  have hmeas : ∀ r : ℕ, MeasurableSet {ω | (r:ℝ≥0∞) + 1 ≤ X ω} := fun r =>
    measurableSet_le measurable_const hX
  calc (∑' r : ℕ, P {ω | (r:ℝ≥0∞) + 1 ≤ X ω})
      = ∑' r : ℕ, ∫⁻ ω, {ω | (r:ℝ≥0∞) + 1 ≤ X ω}.indicator 1 ω ∂P := by
        congr 1; funext r; rw [lintegral_indicator_one (hmeas r)]
    _ = ∫⁻ ω, ∑' r : ℕ, {ω | (r:ℝ≥0∞) + 1 ≤ X ω}.indicator 1 ω ∂P :=
        (lintegral_tsum fun r => (measurable_one.indicator (hmeas r)).aemeasurable).symm
    _ ≤ ∫⁻ ω, X ω ∂P := lintegral_mono fun ω => by
        simpa [indicator] using exam2425_tsum_indicator_le (X ω)

/-- `∑_{r ≥ 1} b/(b+r) = ∞` for `b > 0`. -/
theorem exam2425_tsum_ratio_top (b : ℕ) (hb : 0 < b) :
    (∑' r : ℕ, ENNReal.ofReal ((b:ℝ) / (b + ((r:ℝ) + 1)))) = ⊤ := by
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  have hnn : ∀ r : ℕ, 0 ≤ (b:ℝ) / (b + ((r:ℝ) + 1)) := fun r => by positivity
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  have hlow : ∀ r : ℕ, 1 / ((r + (b + 1) : ℕ) : ℝ) ≤ (b:ℝ) / (b + ((r:ℝ) + 1)) := by
    intro r
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hs2 : Summable (fun r : ℕ => 1 / ((r + (b + 1) : ℕ) : ℝ)) :=
    hs.of_nonneg_of_le (fun r => by positivity) hlow
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (b + 1)).mp hs2)


omit m in
theorem exam2425_untopA_of_eq {t : WithTop ℕ} {k : ℕ} (h : (WithTop.some k) = t) : t.untopA = k := by
  rw [← h]; rfl

/-- Exercise 1, solution of question 3, the martingale-free route (lines 352-356):
for every integer `r ≥ 1`, `P(max_{n ≤ T_b}|S_n| ≥ r) ≥ P(T_{-r} < T_b) = P(S_{T_{-r}∧T_b} = -r)
= b/(b+r)`, which is not summable in `r`; hence `E(max_{n ≤ T_b}|S_n|) = +∞`. -/
theorem source_exam2425_heavytail_max_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let Mx := exam2425MaxAbsUpTo S (exam2425HitTime S b)
    (∀ r : ℕ, 0 < r →
      P {ω | exam2425HitTime S (-(r:ℤ)) ω < exam2425HitTime S b ω} ≤
        P {ω | ENNReal.ofReal r ≤ Mx ω} ∧
      P {ω | exam2425HitTime S (-(r:ℤ)) ω < exam2425HitTime S b ω} =
        P {ω | stoppedValue S (fun ω => min (exam2425HitTime S (-(r:ℤ)) ω)
          (exam2425HitTime S b ω)) ω = -(r:ℝ)} ∧
      P.real {ω | stoppedValue S (fun ω => min (exam2425HitTime S (-(r:ℤ)) ω)
          (exam2425HitTime S b ω)) ω = -(r:ℝ)} = (b:ℝ) / (b + r)) ∧
    ¬ Summable (fun r : ℕ => (b:ℝ) / (b + r)) ∧
    (∫⁻ ω, Mx ω ∂P) = ⊤ := by
  intro S Mx
  obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = (b' : ℤ) := ⟨b.toNat, by omega⟩
  have hb' : 0 < b' := by omega
  have hbR : (0:ℝ) < b' := by exact_mod_cast hb'
  have hpt : ∀ r : ℕ, 0 < r →
      P {ω | exam2425HitTime S (-(r:ℤ)) ω < exam2425HitTime S b' ω} ≤
        P {ω | ENNReal.ofReal r ≤ Mx ω} ∧
      P {ω | exam2425HitTime S (-(r:ℤ)) ω < exam2425HitTime S b' ω} =
        P {ω | stoppedValue S (fun ω => min (exam2425HitTime S (-(r:ℤ)) ω)
          (exam2425HitTime S b' ω)) ω = -(r:ℝ)} ∧
      P.real {ω | stoppedValue S (fun ω => min (exam2425HitTime S (-(r:ℤ)) ω)
          (exam2425HitTime S b' ω)) ω = -(r:ℝ)} = ((b':ℤ):ℝ) / ((b':ℤ) + r) := by
    intro r hr
    obtain ⟨_, hfa, _, _, _, _, hpl⟩ := exam2425_two_barrier_core P ξ hm hi hl r b' hr hb'
    refine ⟨measure_mono fun ω hω => ?_, measure_congr ?_, ?_⟩
    · simp only [mem_ofPred_eq] at hω ⊢
      have hne : exam2425HitTime S (-(r:ℤ)) ω ≠ ⊤ := ne_top_of_lt hω
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hv := exam2425_hit_value hne
      rw [exam2425_untopA_of_eq hk] at hv
      refine le_iSup_of_le k (le_iSup_of_le (by rw [Nat.cast_withTop, hk]; exact hω.le) ?_)
      rw [hv]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hfa] with ω hω
      have hT := hω.1
      constructor
      · intro hlt
        have hmin : min (exam2425HitTime S (-(r:ℤ)) ω) (exam2425HitTime S b' ω) =
            exam2425HitTime S (-(r:ℤ)) ω := min_eq_left hlt.le
        simp only [stoppedValue, hmin]
        have := exam2425_hit_value (ne_top_of_lt hlt)
        rw [this]; push_cast; rfl
      · intro hX
        by_contra hge
        rw [not_lt] at hge
        have hmin : min (exam2425HitTime S (-(r:ℤ)) ω) (exam2425HitTime S b' ω) =
            exam2425HitTime S b' ω := min_eq_right hge
        rw [hmin] at hT
        simp only [stoppedValue, hmin] at hX
        rw [exam2425_hit_value hT] at hX
        have : (0:ℝ) ≤ r := by positivity
        push_cast at hX
        linarith
    · exact hpl.trans (by push_cast; ring)
  refine ⟨hpt, ?_, ?_⟩
  · intro hs
    apply Real.not_summable_one_div_natCast
    push_cast at hs
    have hs' : Summable (fun r : ℕ => 1 / ((r + b' : ℕ) : ℝ)) := by
      refine hs.of_nonneg_of_le (fun r => by positivity) fun r => ?_
      have hb1 : (1:ℝ) ≤ b' := by exact_mod_cast hb'
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    exact (summable_nat_add_iff b').mp hs'
  · have hmeas := exam2425_maxAbs_measurable ξ hm b'
    apply top_le_iff.mp
    calc (⊤ : ℝ≥0∞) = ∑' r : ℕ, ENNReal.ofReal ((b':ℝ) / (b' + ((r:ℝ) + 1))) :=
          (exam2425_tsum_ratio_top b' hb').symm
      _ ≤ ∑' r : ℕ, P {ω | (r:ℝ≥0∞) + 1 ≤ Mx ω} := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          obtain ⟨h1, h2, h3⟩ := hpt (r+1) (Nat.succ_pos r)
          have e : ENNReal.ofReal ((r+1 : ℕ) : ℝ) = (r:ℝ≥0∞) + 1 := by
            rw [ENNReal.ofReal_natCast]; push_cast; rfl
          rw [e] at h1
          refine le_trans ?_ h1
          rw [h2, ← ofReal_measureReal (measure_ne_top _ _), h3]
          push_cast; rfl
      _ ≤ ∫⁻ ω, Mx ω ∂P := exam2425_tsum_tail_le_lintegral P Mx hmeas


theorem exam2425_abs_walk_le (P : Measure Ω) (ξ : ℕ → Ω → ℝ)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) :
    ∀ᵐ ω ∂P, ∀ n, |simpleWalkPath ξ n ω| ≤ n ∧ |simpleWalkPath ξ (n+1) ω - simpleWalkPath ξ n ω| = 1 := by
  have hs : ∀ᵐ ω ∂P, ∀ n, ξ n ω = -1 ∨ ξ n ω = 1 := ae_all_iff.mpr fun n =>
    (simpleWalk_increment_law_properties _ (hl n)).1
  filter_upwards [hs] with ω hω n
  have h1 : ∀ k, |ξ k ω| = 1 := fun k => by rcases hω k with h | h <;> simp [h]
  constructor
  · calc |simpleWalkPath ξ n ω| ≤ ∑ k ∈ Finset.range n, |ξ k ω| := Finset.abs_sum_le_sum_abs _ _
      _ = n := by simp [h1]
  · simp [simpleWalkPath, Finset.sum_range_succ, h1]

/-- Exercise 1, solution of question 3, second half (lines 357-359): the increments are `±1`,
so `max_{0≤n≤T_b}|S_n| ≤ T_b`, whence `E(T_b) = +∞` as well. -/
theorem source_exam2425_heavytail_max_le_time (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := exam2425HitTime S b
    (∀ᵐ ω ∂P, ∀ n, S (n+1) ω - S n ω = 1 ∨ S (n+1) ω - S n ω = -1) ∧
    (∀ᵐ ω ∂P, exam2425MaxAbsUpTo S T ω ≤ sourceStoppingTimeValue T ω) ∧
    (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ := by
  intro S T
  have hle : ∀ᵐ ω ∂P, exam2425MaxAbsUpTo S T ω ≤ sourceStoppingTimeValue T ω := by
    filter_upwards [exam2425_abs_walk_le P ξ hl] with ω hω
    refine iSup₂_le fun n hn => ?_
    calc ENNReal.ofReal |S n ω| ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal (hω n).1
      _ = ENat.toENNReal (n : ℕ∞) := by simp
      _ ≤ sourceStoppingTimeValue T ω := by
          unfold sourceStoppingTimeValue
          exact ENat.toENNReal_le.mpr hn
  refine ⟨?_, hle, ?_⟩
  · have hs : ∀ᵐ ω ∂P, ∀ n, ξ n ω = -1 ∨ ξ n ω = 1 := ae_all_iff.mpr fun n =>
      (simpleWalk_increment_law_properties _ (hl n)).1
    filter_upwards [hs] with ω hω n
    have : S (n+1) ω - S n ω = ξ n ω := by simp [S, simpleWalkPath, Finset.sum_range_succ]
    rw [this]; rcases hω n with h | h <;> simp [h]
  · have hmx := (source_exam2425_heavytail_max_tail P ξ hm hi hl b hb).2.2
    exact top_le_iff.mp (hmx.symm.le.trans (lintegral_mono_ae hle))


/-- Exercise 1, question 3 (lines 127-129): for every integer `b > 0`,
`E(max_{0≤n≤T_b}|S_n|) = ∞` and `E(T_b) = ∞`. -/
theorem source_exam2425_heavytail_infinite_means (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := exam2425HitTime S b
    (∫⁻ ω, exam2425MaxAbsUpTo S T ω ∂P) = ⊤ ∧ (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ :=
  ⟨(source_exam2425_heavytail_max_tail P ξ hm hi hl b hb).2.2,
    (source_exam2425_heavytail_max_le_time P ξ hm hi hl b hb).2.2⟩

omit m in
/-- The envelope `sup_n |S_{n ∧ T}|` equals `max_{0 ≤ n ≤ T} |S_n|`. -/
theorem exam2425_envelope_eq (S : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal |stoppedProcess S T n ω|) = exam2425MaxAbsUpTo S T ω := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    by_cases hn : (WithTop.some n) ≤ T ω
    · have hmin : min (WithTop.some n) (T ω) = WithTop.some n := min_eq_left hn
      simp only [stoppedProcess, hmin, exam2425_untopA_coe]
      exact le_iSup_of_le n (le_iSup_of_le hn le_rfl)
    · rw [not_le] at hn
      have hne : T ω ≠ ⊤ := ne_top_of_lt hn
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hmin : min (WithTop.some n) (T ω) = T ω := min_eq_right hn.le
      simp only [stoppedProcess, hmin, exam2425_untopA_of_eq hk]
      exact le_iSup_of_le k (le_iSup_of_le hk.le le_rfl)
  · refine iSup₂_le fun n hn => ?_
    have hmin : min (WithTop.some n) (T ω) = WithTop.some n := min_eq_left hn
    refine le_iSup_of_le n ?_
    simp only [stoppedProcess, hmin, exam2425_untopA_coe, le_refl]

/-- Exercise 1, solution of question 3 (lines 342-350): `T_b < ∞` a.s.; `(S_{n∧T_b})` is not
uniformly integrable (otherwise Doob's stopping theorem would give `0 = E(S_0) = E(S_{T_b}) = b`);
in particular it is not dominated by an integrable variable, and its envelope
`sup_n |S_{n∧T_b}| = max_{n≤T_b}|S_n|` is not integrable; the increments are `±1` (bounded
oscillations) and `T_b` is not integrable. -/
theorem source_exam2425_heavytail_not_UI (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := exam2425HitTime S b
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ (∫ ω, S 0 ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, stoppedValue S T ω = b) ∧
    ¬ UniformIntegrable (stoppedProcess S T) 1 P ∧
    (¬ ∃ g : Ω → ℝ, Integrable g P ∧ ∀ n, ∀ᵐ ω ∂P, |stoppedProcess S T n ω| ≤ g ω) ∧
    (∀ ω, (⨆ n : ℕ, ENNReal.ofReal |stoppedProcess S T n ω|) = exam2425MaxAbsUpTo S T ω) ∧
    (∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal |stoppedProcess S T n ω| ∂P) = ⊤ ∧
    (∀ᵐ ω ∂P, ∀ n, |S (n+1) ω - S n ω| = 1) ∧
    (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ := by
  intro S T
  have hfin := source_exam2425_heavytail_hit_finite P ξ hm hi hl b hb
  obtain ⟨_, _, _, _, hu⟩ := source_symmetric_integer_walk_first_hit_mean P ξ hm hi hl 0 b (by omega)
  simp only [Int.cast_zero, add_zero] at hu
  have hnotUI : ¬ UniformIntegrable (stoppedProcess S T) 1 P := by
    rcases hu with h | h
    · exact absurd hfin h
    · exact h
  have henv := exam2425_envelope_eq S T
  have hmx := (source_exam2425_heavytail_max_tail P ξ hm hi hl b hb).2.2
  have htop : (∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal |stoppedProcess S T n ω| ∂P) = ⊤ := by
    simp only [henv]; exact hmx
  refine ⟨hfin, by simp [S], ?_, hnotUI, ?_, henv, htop,
    (exam2425_abs_walk_le P ξ hl).mono fun ω h n => (h n).2,
    (source_exam2425_heavytail_max_le_time P ξ hm hi hl b hb).2.2⟩
  · filter_upwards [hfin] with ω hω
    exact exam2425_hit_value hω
  · rintro ⟨g, hg, hdom⟩
    have hle : ∀ᵐ ω ∂P, (⨆ n : ℕ, ENNReal.ofReal |stoppedProcess S T n ω|) ≤ ENNReal.ofReal (g ω) := by
      filter_upwards [ae_all_iff.mpr hdom] with ω hω
      exact iSup_le fun n => ENNReal.ofReal_le_ofReal (hω n)
    have := lintegral_mono_ae hle
    rw [htop, top_le_iff] at this
    exact hg.lintegral_lt_top.ne (by rw [← this])


/-- Exercise 1, solution of question 4 (lines 361-368): for a positive random variable `X`,
Fubini–Tonelli gives `E(X) = E ∫_0^X dr = E ∫_0^∞ 1_{X ≥ r} dr = ∫_0^∞ P(X ≥ r) dr`. -/
theorem source_exam2425_layer_cake (P : Measure Ω) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (hpos : 0 ≤ᵐ[P] X) :
    (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ∫⁻ ω, (∫⁻ _ in Ioc 0 (X ω), (1:ℝ≥0∞)) ∂P ∧
    (∫⁻ ω, (∫⁻ _ in Ioc 0 (X ω), (1:ℝ≥0∞)) ∂P) =
      ∫⁻ ω, (∫⁻ r in Ioi 0, {r : ℝ | r ≤ X ω}.indicator 1 r) ∂P ∧
    (∫⁻ ω, (∫⁻ r in Ioi 0, {r : ℝ | r ≤ X ω}.indicator 1 r) ∂P) =
      ∫⁻ r in Ioi 0, P {ω | r ≤ X ω} := by
  have h1 : ∀ x : ℝ, (∫⁻ _ in Ioc 0 x, (1:ℝ≥0∞)) = ENNReal.ofReal x := fun x => by
    rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
  have h2 : ∀ x : ℝ, (∫⁻ r in Ioi 0, {r : ℝ | r ≤ x}.indicator 1 r) = ENNReal.ofReal x := fun x => by
    show (∫⁻ r in Ioi 0, (Iic x).indicator 1 r) = _
    rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rw [show Iic x ∩ Ioi 0 = Ioc 0 x by ext r; simp [and_comm]]
    rw [Real.volume_Ioc, sub_zero]
  refine ⟨lintegral_congr fun ω => (h1 _).symm, lintegral_congr fun ω => (h1 _).trans (h2 _).symm, ?_⟩
  rw [lintegral_congr fun ω => h2 (X ω)]
  exact lintegral_eq_lintegral_meas_le P hpos hX

theorem exam2425_tail_antitone (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) :
    Antitone (fun r : ℝ => P.real {ω | r ≤ X ω}) := fun r s hrs =>
  measureReal_mono fun ω (h : s ≤ X ω) => (hrs.trans h : r ≤ X ω)

/-- Exercise 1, solution of question 4 (lines 369-373), first sentence: for a positive random
variable `X`, `E(X) = ∞` iff `r ↦ P(X ≥ r)` is not integrable on `(0,∞)`. -/
theorem source_exam2425_infinite_mean_iff (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ)
    (hX : AEMeasurable X P) (hpos : 0 ≤ᵐ[P] X) :
    (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ⊤ ↔
      ¬ IntegrableOn (fun r : ℝ => P.real {ω | r ≤ X ω}) (Ioi 0) := by
  have hmeas : Measurable (fun r : ℝ => P.real {ω | r ≤ X ω}) :=
    (exam2425_tail_antitone P X).measurable
  have heq : (∫⁻ r in Ioi 0, ‖P.real {ω | r ≤ X ω}‖ₑ) = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
    rw [lintegral_eq_lintegral_meas_le P hpos hX]
    refine lintegral_congr fun r => ?_
    rw [Real.enorm_eq_ofReal measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
  constructor
  · intro htop hint
    have := hint.2
    rw [HasFiniteIntegral, heq, htop] at this
    exact lt_irrefl _ this
  · intro hnot
    by_contra hne
    exact hnot ⟨hmeas.aestronglyMeasurable, by rw [HasFiniteIntegral, heq]; exact lt_top_iff_ne_top.mpr hne⟩

/-- Layer-cake transfer to an a.s. finite `[0,∞]`-valued variable. -/
theorem exam2425_enn_tails (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤) :
    (∫⁻ ω, X ω ∂P) = ∫⁻ r in Ioi 0, P {ω | ENNReal.ofReal r ≤ X ω} ∧
    ((∫⁻ ω, X ω ∂P) = ⊤ ↔
      ¬ IntegrableOn (fun r : ℝ => P.real {ω | ENNReal.ofReal r ≤ X ω}) (Ioi 0)) := by
  have hXr : AEMeasurable (fun ω => (X ω).toReal) P := hX.ennreal_toReal.aemeasurable
  have hpos : 0 ≤ᵐ[P] (fun ω => (X ω).toReal) := ae_of_all _ fun ω => ENNReal.toReal_nonneg
  have hlin : (∫⁻ ω, X ω ∂P) = ∫⁻ ω, ENNReal.ofReal ((X ω).toReal) ∂P :=
    lintegral_congr_ae (hfin.mono fun ω h => (ENNReal.ofReal_toReal h).symm)
  have hset : ∀ r : ℝ, 0 < r →
      {ω | ENNReal.ofReal r ≤ X ω} =ᵐ[P] {ω | r ≤ (X ω).toReal} := fun r hr => by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hfin] with ω hω
    exact ENNReal.ofReal_le_iff_le_toReal hω
  have hcongr : ∀ r ∈ Ioi (0:ℝ), P {ω | ENNReal.ofReal r ≤ X ω} = P {ω | r ≤ (X ω).toReal} :=
    fun r hr => measure_congr (hset r hr)
  have hcongr' : EqOn (fun r : ℝ => P.real {ω | ENNReal.ofReal r ≤ X ω})
      (fun r => P.real {ω | r ≤ (X ω).toReal}) (Ioi 0) := fun r hr => by
    simp only [measureReal_def, hcongr r hr]
  constructor
  · rw [hlin, lintegral_eq_lintegral_meas_le P hpos hXr]
    exact (setLIntegral_congr_fun measurableSet_Ioi hcongr).symm
  · rw [hlin, source_exam2425_infinite_mean_iff P _ hXr hpos]
    exact not_congr (integrableOn_congr_fun hcongr' measurableSet_Ioi).symm


theorem exam2425_exceed_pos (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞)
    (htop : (∫⁻ ω, X ω ∂P) = ⊤) (R : ℝ) : 0 < P {ω | ENNReal.ofReal R < X ω} := by
  by_contra h
  rw [not_lt, nonpos_iff_eq_zero] at h
  have hle : ∀ᵐ ω ∂P, X ω ≤ ENNReal.ofReal R := by
    rw [ae_iff]; simpa [not_le] using h
  have := lintegral_mono_ae hle
  rw [htop, lintegral_const, measure_univ, mul_one, top_le_iff] at this
  exact ENNReal.ofReal_ne_top this

/-- Exercise 1, question 4 (lines 130-132), with the conclusion of its solution
(lines 369-373, second sentence): the tails `r ↦ P(max_{n≤T_b}|S_n| ≥ r)` and `r ↦ P(T_b ≥ r)`
are not integrable on `(0,∞)` (heavy tails), they are bounded below by `b/(b+r)` for integers
`r ≥ 1`, and both variables exceed every threshold `R` with positive probability. -/
theorem source_exam2425_heavytail_tails (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) (b : ℤ) (hb : 0 < b) :
    let S := simpleWalkPath ξ
    let T := exam2425HitTime S b
    let Mx := exam2425MaxAbsUpTo S T
    let Tv := sourceStoppingTimeValue T
    (∫⁻ r in Ioi 0, P {ω | ENNReal.ofReal r ≤ Mx ω}) = ⊤ ∧
    ¬ IntegrableOn (fun r : ℝ => P.real {ω | ENNReal.ofReal r ≤ Mx ω}) (Ioi 0) ∧
    (∫⁻ r in Ioi 0, P {ω | ENNReal.ofReal r ≤ Tv ω}) = ⊤ ∧
    ¬ IntegrableOn (fun r : ℝ => P.real {ω | ENNReal.ofReal r ≤ Tv ω}) (Ioi 0) ∧
    (∀ r : ℕ, 0 < r → ENNReal.ofReal ((b:ℝ) / (b + r)) ≤ P {ω | ENNReal.ofReal r ≤ Mx ω} ∧
      ENNReal.ofReal ((b:ℝ) / (b + r)) ≤ P {ω | ENNReal.ofReal r ≤ Tv ω}) ∧
    (∀ R : ℝ, 0 < P {ω | ENNReal.ofReal R < Mx ω} ∧ 0 < P {ω | ENNReal.ofReal R < Tv ω}) := by
  intro S T Mx Tv
  have hfin := source_exam2425_heavytail_hit_finite P ξ hm hi hl b hb
  obtain ⟨hMtop, hTtop⟩ := source_exam2425_heavytail_infinite_means P ξ hm hi hl b hb
  have hle := (source_exam2425_heavytail_max_le_time P ξ hm hi hl b hb).2.1
  have hTvfin : ∀ᵐ ω ∂P, Tv ω ≠ ⊤ := hfin.mono fun ω h => by
    change ENat.toENNReal (T ω) ≠ ⊤
    exact ENat.toENNReal_ne_top.mpr h
  have hMfin : ∀ᵐ ω ∂P, Mx ω ≠ ⊤ := by
    filter_upwards [hTvfin, hle] with ω h1 h2
    exact ne_top_of_le_ne_top h1 h2
  have hMm : Measurable Mx := exam2425_maxAbs_measurable ξ hm b
  have hTm : Measurable Tv :=
    (source_stoppingTime_lintegral_survival P _ T (exam2425_hit_isStoppingTime ξ hm b)).1
  obtain ⟨hM1, hM2⟩ := exam2425_enn_tails P Mx hMm hMfin
  obtain ⟨hT1, hT2⟩ := exam2425_enn_tails P Tv hTm hTvfin
  have htail := (source_exam2425_heavytail_max_tail P ξ hm hi hl b hb).1
  refine ⟨hM1 ▸ hMtop, hM2.mp hMtop, hT1 ▸ hTtop, hT2.mp hTtop, fun r hr => ?_, fun R =>
    ⟨exam2425_exceed_pos P Mx hMtop R, exam2425_exceed_pos P Tv hTtop R⟩⟩
  obtain ⟨h1, h2, h3⟩ := htail r hr
  have hM : ENNReal.ofReal ((b:ℝ) / (b + r)) ≤ P {ω | ENNReal.ofReal r ≤ Mx ω} := by
    rw [← h3, ofReal_measureReal (measure_ne_top _ _), ← h2]; exact h1
  refine ⟨hM, hM.trans (measure_mono_ae ?_)⟩
  filter_upwards [hle] with ω hω h
  exact le_trans h hω


/-- Exercise 1, model (lines 117-122): `S_0 = 0`, i.i.d. increments of law `(δ_1+δ_{-1})/2`,
integer values, and `T_a = inf {n ∈ ℕ : S_n = a}` (with `inf ∅ = ∞`), a stopping time of the
natural filtration. -/
theorem source_exam2425_heavytail_model (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) :
    let S := simpleWalkPath ξ
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable ξ hm n).stronglyMeasurable)
    (∀ ω, S 0 ω = 0) ∧ (∀ n ω, S (n+1) ω - S n ω = ξ n ω) ∧ iIndepFun ξ P ∧
    (∀ n, HasLaw (ξ n) ((2:ℝ≥0∞)⁻¹ • Measure.dirac (1:ℝ) + (2:ℝ≥0∞)⁻¹ • Measure.dirac (-1:ℝ)) P) ∧
    (∀ᵐ ω ∂P, ∀ n, ∃ z : ℤ, S n ω = z) ∧
    ∀ a : ℤ, IsStoppingTime F (exam2425HitTime S a) ∧
      (∀ ω, exam2425HitTime S a ω = ⊤ ↔ ∀ n, S n ω ≠ a) ∧
      (∀ ω (n : ℕ), exam2425HitTime S a ω ≤ n ↔ ∃ j ≤ n, S j ω = a) ∧
      (∀ ω (n : ℕ), exam2425HitTime S a ω = n ↔ S n ω = a ∧ ∀ j < n, S j ω ≠ a) := by
  intro S F
  have hs : ∀ᵐ ω ∂P, ∀ n, ξ n ω = -1 ∨ ξ n ω = 1 := ae_all_iff.mpr fun n =>
    (simpleWalk_increment_law_properties _ (hl n)).1
  have hle : ∀ (a : ℤ) ω (n : ℕ), exam2425HitTime S a ω ≤ n ↔ ∃ j ≤ n, S j ω = a := by
    intro a ω n
    rw [exam2425HitTime, Nat.cast_withTop, hittingAfter_le_iff]
    simp
  refine ⟨fun ω => by simp [S], fun n ω => by simp [S, simpleWalkPath, Finset.sum_range_succ],
    hi, hl, ?_, fun a => ⟨exam2425_hit_isStoppingTime ξ hm a, fun ω => ?_, hle a, fun ω n => ?_⟩⟩
  · filter_upwards [hs] with ω hω n
    induction n with
    | zero => exact ⟨0, by simp [S]⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      have : S (n+1) ω = S n ω + ξ n ω := by simp [S, simpleWalkPath, Finset.sum_range_succ]
      rcases hω n with h | h
      · exact ⟨z - 1, by rw [this, hz, h]; push_cast; ring⟩
      · exact ⟨z + 1, by rw [this, hz, h]; push_cast; ring⟩
  · rw [exam2425HitTime, hittingAfter_eq_top_iff]; simp
  · constructor
    · intro h
      have h1 := (hle a ω n).mp h.le
      obtain ⟨j, hj, hjs⟩ := h1
      have hne : exam2425HitTime S a ω ≠ ⊤ := by rw [h]; exact WithTop.natCast_ne_top n
      refine ⟨?_, fun j hj hjs => ?_⟩
      · have := exam2425_hit_value hne
        rwa [exam2425_untopA_of_eq (by rw [h, Nat.cast_withTop])] at this
      · have := (hle a ω j).mpr ⟨j, le_rfl, hjs⟩
        rw [h] at this
        exact absurd (by exact_mod_cast this : n ≤ j) (not_le.mpr hj)
    · rintro ⟨hn, hlt⟩
      apply le_antisymm ((hle a ω n).mpr ⟨n, le_rfl, hn⟩)
      by_contra hc
      rw [not_le] at hc
      have hne : exam2425HitTime S a ω ≠ ⊤ := ne_top_of_lt hc
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hv := exam2425_hit_value hne
      rw [exam2425_untopA_of_eq hk] at hv
      rw [← hk, Nat.cast_withTop, WithTop.coe_lt_coe] at hc
      exact hlt k hc hv

end ProSto.Martingales
