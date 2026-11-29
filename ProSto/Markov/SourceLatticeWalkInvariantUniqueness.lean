import ProSto.Markov.SourceLatticeWalkInvariantFacts
import ProSto.Markov.SourceLatticeWalkDimensionClasses
import ProSto.Markov.LatticeCubicProjectionTransience
import Mathlib.Analysis.Convex.KreinMilman

/-! Simple random walk on `ℤᵈ`, `ch-markov.tex` lines 3990–3996: "Les seules mesures
invariantes sont les multiples de la mesure de comptage sur `ℤᵈ`", for every `d ≥ 1`.

The invariance equation of the symmetric walk says that `x ↦ μ{x}` is a nonnegative
harmonic function. We prove the Choquet–Deny / Liouville theorem for nonnegative
harmonic functions of the simple walk on `ℤᵈ` (every dimension, no recurrence
needed): the set `K` of nonnegative harmonic functions with `u(0) = 1` is convex and
compact in `ℝ^{ℤᵈ}` (Harnack: `u(x ± eᵢ) ≤ 2d u(x)`); an extreme point `u` of `K`
satisfies `u(x+e) = u(e) u(x)` for every unit step `e` (since `x ↦ u(x+e)/u(e)` is in
`K` and `u` is a convex combination of it and of another element of `K`); harmonicity
at `0` and `t + 1/t ≥ 2` then force `u(e) = 1`, so `u ≡ 1`; by Krein–Milman `K = {1}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Harmonic functions of the simple random walk on `ℤᵈ` (`2d u(x) = ∑ u(x ± eᵢ)`). -/
def latticeWalkHarmonic (d : ℕ) (u : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ x, ∑ s : Fin d × Bool, u (x + signedCoordinateStep s) = 2 * d * u x

/-- The `ℓ¹` length `|x|₁ = ∑ |xᵢ|`. -/
def latticeL1 {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

theorem signedCoordinateStep_flip {d : ℕ} (i : Fin d) (b : Bool) :
    signedCoordinateStep (i, !b) = - signedCoordinateStep (i, b) := by
  funext j
  by_cases h : j = i <;> cases b <;> simp [signedCoordinateStep, h]

theorem latticeL1_neg {d : ℕ} (x : Fin d → ℤ) : latticeL1 (-x) = latticeL1 x := by
  simp [latticeL1]

theorem latticeL1_zero {d : ℕ} : latticeL1 (0 : Fin d → ℤ) = 0 := by simp [latticeL1]

/-- Descent: every nonzero site has a neighbour strictly closer to the origin. -/
theorem latticeL1_descent {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) :
    ∃ s : Fin d × Bool, latticeL1 (x - signedCoordinateStep s) < latticeL1 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi : x i ≠ 0 := hi
  refine ⟨(i, decide (0 < x i)), ?_⟩
  unfold latticeL1
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst h
      simp only [Pi.sub_apply, signedCoordinateStep, ite_true]
      by_cases hp : 0 < x j <;> simp [hp] <;> omega
    · simp [signedCoordinateStep, h]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [Pi.sub_apply, signedCoordinateStep, ite_true]
    have : x i ≠ 0 := hi
    by_cases hp : 0 < x i <;> simp [hp] <;> omega

variable {d : ℕ}

theorem latticeWalkHarmonic_shift {u : (Fin d → ℤ) → ℝ} (hu : latticeWalkHarmonic d u)
    (a : Fin d → ℤ) : latticeWalkHarmonic d (fun x => u (a + x)) := by
  intro x
  simp only [← add_assoc]
  exact hu (a + x)

/-- Harnack inequality `u(x + e) ≤ 2d u(x)`. -/
theorem latticeWalkHarmonic_harnack {u : (Fin d → ℤ) → ℝ} (hu : latticeWalkHarmonic d u)
    (hpos : ∀ x, 0 ≤ u x) (x : Fin d → ℤ) (s : Fin d × Bool) :
    u (x + signedCoordinateStep s) ≤ 2 * d * u x := by
  rw [← hu x]
  exact Finset.single_le_sum (f := fun s => u (x + signedCoordinateStep s))
    (fun s _ => hpos _) (Finset.mem_univ s)

theorem latticeWalkHarmonic_bound {u : (Fin d → ℤ) → ℝ} (hd : 0 < d)
    (hu : latticeWalkHarmonic d u) (hpos : ∀ x, 0 ≤ u x) (x : Fin d → ℤ) :
    u x ≤ (2 * d : ℝ) ^ latticeL1 x * u 0 := by
  have h1 : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  induction hn : latticeL1 x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = 0
    · subst hx
      exact le_mul_of_one_le_left (hpos 0) (one_le_pow₀ h1)
    · obtain ⟨s, hs⟩ := latticeL1_descent hx
      have hy := ih _ (hn ▸ hs) (x - signedCoordinateStep s) rfl
      have hh := latticeWalkHarmonic_harnack hu hpos (x - signedCoordinateStep s) s
      rw [sub_add_cancel] at hh
      have hle : (2 * d : ℝ) ^ (latticeL1 (x - signedCoordinateStep s) + 1) ≤ (2 * d) ^ n :=
        pow_le_pow_right₀ h1 (by omega)
      calc u x ≤ 2 * d * u (x - signedCoordinateStep s) := hh
        _ ≤ 2 * d * ((2 * d : ℝ) ^ latticeL1 (x - signedCoordinateStep s) * u 0) :=
          mul_le_mul_of_nonneg_left hy (by linarith)
        _ = (2 * d : ℝ) ^ (latticeL1 (x - signedCoordinateStep s) + 1) * u 0 := by ring
        _ ≤ (2 * d) ^ n * u 0 := mul_le_mul_of_nonneg_right hle (hpos 0)

theorem latticeWalkHarmonic_lower {u : (Fin d → ℤ) → ℝ} (hd : 0 < d)
    (hu : latticeWalkHarmonic d u) (hpos : ∀ x, 0 ≤ u x) (x : Fin d → ℤ) :
    u 0 ≤ (2 * d : ℝ) ^ latticeL1 x * u x := by
  have h := latticeWalkHarmonic_bound hd (latticeWalkHarmonic_shift hu x) (fun y => hpos _) (-x)
  simpa [latticeL1_neg] using h

/-- A function invariant under all unit steps is constant. -/
theorem lattice_step_invariant_const {u : (Fin d → ℤ) → ℝ}
    (h : ∀ x s, u (x + signedCoordinateStep s) = u x) (x : Fin d → ℤ) : u x = u 0 := by
  induction hn : latticeL1 x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = 0
    · rw [hx]
    · obtain ⟨s, hs⟩ := latticeL1_descent hx
      have := h (x - signedCoordinateStep s) s
      rw [sub_add_cancel] at this
      rw [this]
      exact ih _ (hn ▸ hs) _ rfl

/-- The compact convex set of normalized nonnegative harmonic functions. -/
def latticeHarmonicSet (d : ℕ) : Set ((Fin d → ℤ) → ℝ) :=
  {u | (∀ x, 0 ≤ u x) ∧ latticeWalkHarmonic d u ∧ u 0 = 1}

theorem latticeHarmonicSet_convex : Convex ℝ (latticeHarmonicSet d) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2.1 x, hv.2.1 x]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.2.2, hv.2.2]
    linarith

theorem latticeHarmonicSet_isClosed : IsClosed (latticeHarmonicSet d) := by
  have e : latticeHarmonicSet d =
      (⋂ x, {u : (Fin d → ℤ) → ℝ | 0 ≤ u x}) ∩
        ((⋂ x, {u : (Fin d → ℤ) → ℝ |
          ∑ s : Fin d × Bool, u (x + signedCoordinateStep s) = 2 * d * u x}) ∩
          {u | u 0 = 1}) := by
    ext u
    simp [latticeHarmonicSet, latticeWalkHarmonic]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x))
    (IsClosed.inter (isClosed_iInter fun x => isClosed_eq ?_ ?_)
      (isClosed_eq (continuous_apply 0) continuous_const))
  · exact continuous_finsetSum _ fun s _ => continuous_apply _
  · exact continuous_const.mul (continuous_apply x)

theorem latticeHarmonicSet_isCompact (hd : 0 < d) : IsCompact (latticeHarmonicSet d) := by
  refine (isCompact_univ_pi (fun x : Fin d → ℤ =>
    isCompact_Icc (a := (0 : ℝ)) (b := (2 * d : ℝ) ^ latticeL1 x))).of_isClosed_subset
    latticeHarmonicSet_isClosed ?_
  intro u hu x _
  refine ⟨hu.1 x, ?_⟩
  have := latticeWalkHarmonic_bound hd hu.2.1 hu.1 x
  rwa [hu.2.2, mul_one] at this

/-- Extreme points of `K` are multiplicative along unit steps. -/
theorem latticeHarmonicSet_extreme_mul (hd : 0 < d) {u : (Fin d → ℤ) → ℝ}
    (hu : u ∈ (latticeHarmonicSet d).extremePoints ℝ) (s : Fin d × Bool) (x : Fin d → ℤ) :
    u (x + signedCoordinateStep s) = u (signedCoordinateStep s) * u x := by
  obtain ⟨hK, hext⟩ := mem_extremePoints_iff_left.mp hu
  obtain ⟨hpos, hharm, h0⟩ := hK
  have hdpos : (0 : ℝ) < 2 * d := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                     linarith
  have hstrict : ∀ y, 0 < u y := fun y => by
    have h := latticeWalkHarmonic_lower hd hharm hpos y
    rw [h0] at h
    by_contra hc
    have : u y = 0 := le_antisymm (not_lt.mp hc) (hpos y)
    rw [this, mul_zero] at h
    linarith
  set e := signedCoordinateStep s
  set c := u e
  have hc : 0 < c := hstrict e
  -- `c < 2d`, because the flipped step also contributes
  have hc2 : c < 2 * d := by
    have hsum := hharm 0
    rw [h0, mul_one] at hsum
    obtain ⟨i, b⟩ := s
    have hne : ((i, !b) : Fin d × Bool) ≠ (i, b) := by simp
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => u (0 + signedCoordinateStep s))
      (Finset.subset_univ {(i, b), (i, !b)}) (fun s _ _ => hpos _)
    rw [Finset.sum_pair (Ne.symm hne), hsum] at h2
    have := hstrict (0 + signedCoordinateStep (i, !b))
    simp only [zero_add] at h2 this
    change c + _ ≤ _ at h2
    linarith
  set l := c / (2 * d)
  have hl0 : 0 < l := div_pos hc hdpos
  have hl1 : l < 1 := (div_lt_one hdpos).mpr hc2
  let v : (Fin d → ℤ) → ℝ := fun y => u (y + e) / c
  let w : (Fin d → ℤ) → ℝ := fun y => (u y - u (y + e) / (2 * d)) / (1 - l)
  have hvK : v ∈ latticeHarmonicSet d := by
    refine ⟨fun y => div_nonneg (hpos _) hc.le, fun y => ?_, ?_⟩
    · simp only [v, ← Finset.sum_div]
      have := hharm (y + e)
      simp only [add_right_comm y e] at this
      rw [this]; ring
    · simp [v, c]
      exact hc.ne'
  have hwK : w ∈ latticeHarmonicSet d := by
    refine ⟨fun y => ?_, fun y => ?_, ?_⟩
    · apply div_nonneg _ (by linarith)
      have hh := latticeWalkHarmonic_harnack hharm hpos y s
      rw [sub_nonneg, div_le_iff₀ hdpos]
      linarith
    · simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hharm y]
      have := hharm (y + e)
      simp only [add_right_comm y e] at this
      rw [this]; ring
    · simp only [w, zero_add, h0]
      change (1 - c / (2 * d)) / (1 - l) = 1
      exact div_self (by linarith)
  have hseg : u ∈ openSegment ℝ v w := by
    refine ⟨l, 1 - l, hl0, by linarith, by ring, ?_⟩
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, w, l]
    have h1 : (1 : ℝ) - c / (2 * d) ≠ 0 := by
      have : c / (2 * d) < 1 := hl1
      linarith
    have h3 : (d : ℝ) * 2 - c ≠ 0 := by linarith
    have h4 : (2 : ℝ) * d - c ≠ 0 := by linarith
    field_simp
    ring
  have hv := hext v hvK w hwK hseg
  have := congrFun hv x
  simp only [v] at this
  rw [div_eq_iff hc.ne'] at this
  rw [this]; ring

/-- The only extreme point of `K` is the constant function `1`. -/
theorem latticeHarmonicSet_extremePoints (hd : 0 < d) :
    (latticeHarmonicSet d).extremePoints ℝ ⊆ {fun _ => 1} := by
  intro u hu
  have hK := (mem_extremePoints_iff_left.mp hu).1
  obtain ⟨hpos, hharm, h0⟩ := hK
  have hmul := latticeHarmonicSet_extreme_mul hd hu
  set a : Fin d × Bool → ℝ := fun s => u (signedCoordinateStep s)
  have hstrict : ∀ y, 0 < u y := fun y => by
    have h := latticeWalkHarmonic_lower hd hharm hpos y
    rw [h0] at h
    by_contra hc
    have : u y = 0 := le_antisymm (not_lt.mp hc) (hpos y)
    rw [this, mul_zero] at h
    linarith
  -- `a(i,b) a(i,!b) = 1`
  have hinv : ∀ i b, a (i, b) * a (i, !b) = 1 := by
    intro i b
    have := hmul (i, b) (signedCoordinateStep (i, !b))
    rw [signedCoordinateStep_flip, neg_add_cancel, h0] at this
    simp only [a]
    rw [signedCoordinateStep_flip, mul_comm]
    have h' := hmul (i, !b) (signedCoordinateStep (i, b))
    rw [signedCoordinateStep_flip, add_neg_cancel, h0] at h'
    linarith
  have hsum : ∑ i, (a (i, true) + a (i, false)) = ∑ _i : Fin d, (2 : ℝ) := by
    have h := hharm 0
    rw [h0, mul_one, Fintype.sum_prod_type] at h
    simp only [zero_add, Fintype.sum_bool] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h]; ring
  have hge : ∀ i ∈ (Finset.univ : Finset (Fin d)), (2 : ℝ) ≤ a (i, true) + a (i, false) := by
    intro i _
    have h1 := hinv i true
    have hp := hstrict (signedCoordinateStep (i, true))
    simp only [Bool.not_true] at h1
    change 0 < a (i, true) at hp
    nlinarith [sq_nonneg (a (i, true) - 1)]
  have heq := (Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm
  have hone : ∀ s, a s = 1 := by
    rintro ⟨i, b⟩
    have h2 := heq i (Finset.mem_univ i)
    have h1 := hinv i true
    have hp := hstrict (signedCoordinateStep (i, true))
    simp only [Bool.not_true] at h1
    change 0 < a (i, true) at hp
    have ht : a (i, true) = 1 := by nlinarith [sq_nonneg (a (i, true) - 1)]
    cases b
    · rw [ht] at h1; linarith
    · exact ht
  have hstep : ∀ x s, u (x + signedCoordinateStep s) = u x := by
    intro x s
    rw [hmul s x]
    have := hone s
    simp only [a] at this
    rw [this, one_mul]
  have hc := lattice_step_invariant_const hstep
  funext x
  rw [hc x, h0]

/-- `K = {1}` by Krein–Milman. -/
theorem latticeHarmonicSet_eq (hd : 0 < d) : latticeHarmonicSet d ⊆ {fun _ => 1} := by
  rw [← closure_convexHull_extremePoints (latticeHarmonicSet_isCompact hd)
    latticeHarmonicSet_convex]
  calc closure (convexHull ℝ ((latticeHarmonicSet d).extremePoints ℝ))
      ⊆ closure (convexHull ℝ {fun _ => (1 : ℝ)}) :=
        closure_mono (convexHull_mono (latticeHarmonicSet_extremePoints hd))
    _ = {fun _ => 1} := by rw [convexHull_singleton, closure_singleton]

/-- Choquet–Deny / Liouville theorem for the simple random walk on `ℤᵈ`, every `d ≥ 1`:
a nonnegative harmonic function is constant. -/
theorem source_lattice_walk_nonneg_harmonic_const (d : ℕ) (hd : 0 < d)
    (u : (Fin d → ℤ) → ℝ) (hpos : ∀ x, 0 ≤ u x) (hu : latticeWalkHarmonic d u) :
    ∀ x, u x = u 0 := by
  intro x
  rcases (hpos 0).eq_or_lt with h0 | h0
  · have := latticeWalkHarmonic_bound hd hu hpos x
    rw [← h0, mul_zero] at this
    rw [← h0]; exact le_antisymm this (hpos x)
  · have hK : (fun y => (u 0)⁻¹ * u y) ∈ latticeHarmonicSet d := by
      refine ⟨fun y => mul_nonneg (inv_nonneg.mpr h0.le) (hpos y), fun y => ?_, ?_⟩
      · simp only [← Finset.mul_sum, hu y]; ring
      · exact inv_mul_cancel₀ h0.ne'
    have := congrFun (Set.mem_singleton_iff.mp (latticeHarmonicSet_eq hd hK)) x
    field_simp at this
    linarith

/-- The invariance equation of the walk is harmonicity of the singleton masses. -/
theorem lattice_walk_invariant_harmonic (d : ℕ) (hd : 0 < d) (μ : Measure (Fin d → ℤ))
    (hf : ∀ x, μ {x} ≠ ⊤)
    (hinv : InvariantENNWeight (fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y})
      (fun x => μ {x})) :
    latticeWalkHarmonic d (fun x => (μ {x}).toReal) := by
  intro y
  have h := hinv y
  simp only at h
  rw [show (fun z => latticeWalkStepKernel d hd z {y} * μ {z}) =
      fun z => latticeWalkStepKernel d hd y {z} * μ {z} from
      funext fun z => by rw [latticeWalk_symmetric d hd z y]] at h
  rw [lattice_kernel_average d hd y (fun z => μ {z})] at h
  have h2 : (∑ s : Fin d × Bool, μ {y + signedCoordinateStep s}) = 2 * (d : ℝ≥0∞) * μ {y} := by
    rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel (by simp; omega)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)), one_mul]
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_sum (fun s _ => hf _), ENNReal.toReal_mul, ENNReal.toReal_mul] at h3
  simpa using h3

/-- Source sentence (lines 3992–3993), every `d ≥ 1`: the invariant measures of the simple
random walk on `ℤᵈ` (chapter convention: nonzero, finite on singletons) are exactly the
multiples `c · count`, `0 < c < ∞`, of the counting measure. -/
theorem source_lattice_walk_invariant_measures_eq_counting_multiples (d : ℕ) (hd : 0 < d)
    (μ : Measure (Fin d → ℤ)) :
    chapterInvariantMeasure (fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}) μ ↔
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • Measure.count := by
  constructor
  · rintro ⟨hne, hf, hinv⟩
    have hconst := source_lattice_walk_nonneg_harmonic_const d hd _ (fun x => ENNReal.toReal_nonneg)
      (lattice_walk_invariant_harmonic d hd μ hf hinv)
    have hat : ∀ x, μ {x} = μ {0} := fun x =>
      (ENNReal.toReal_eq_toReal_iff' (hf x) (hf 0)).mp (hconst x)
    have hμ : μ = μ {0} • Measure.count := Measure.ext_of_singleton fun x => by simp [hat x]
    refine ⟨μ {0}, fun h0 => hne ?_, hf 0, hμ⟩
    rw [hμ, h0, zero_smul]
  · rintro ⟨c, hc0, hct, rfl⟩
    exact ((latticeWalk_irreducible_reversible_no_law d hd).2.1 c hc0 hct).1

/-- Lines 3990–3995, assembled for every `d ≥ 1`: irreducibility; the invariant measures are
exactly the multiples of counting measure; they are reversible; there is no invariant law;
all states are null recurrent or all are transient; the period is `2`; `Pⁿ(x,y) ≠ 0`
forces `|y - x|₁ ≡ n (mod 2)`. -/
theorem source_lattice_walk_invariant_classification (d : ℕ) (hd : 0 < d) :
    let K := fun x y : Fin d → ℤ => latticeWalkStepKernel d hd x {y}
    let hr := fun x => probabilityMeasure_atom_sum (latticeWalkStepKernel d hd x)
      ((latticeWalkStepKernel_markov d hd).isProbabilityMeasure x)
    (∀ x y, sourceKernelLeads K x y) ∧
    (∀ μ : Measure (Fin d → ℤ), chapterInvariantMeasure K μ ↔
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • Measure.count) ∧
    (∀ μ : Measure (Fin d → ℤ), chapterInvariantMeasure K μ → SourceReversibleMeasure K μ) ∧
    (¬ ∃ π : Measure (Fin d → ℤ), IsProbabilityMeasure π ∧ chapterInvariantMeasure K π) ∧
    ((∀ x, chapterNullRecurrent K hr x) ∨ (∀ x, sourceStateTransient K hr x)) ∧
    (∀ x, sourceKernelPeriod (fun a b : Fin d → ℤ => (K a b).toReal) x = 2) ∧
    (∀ n x y, countableKernelPower K n x y ≠ 0 →
      (∑ j, (y j : ZMod 2)) = (∑ j, (x j : ZMod 2)) + n) := by
  intro K hr
  obtain ⟨hi, hcount, hnolaw⟩ := latticeWalk_irreducible_reversible_no_law d hd
  refine ⟨hi, source_lattice_walk_invariant_measures_eq_counting_multiples d hd, ?_, hnolaw,
    (source_lattice_walk_transient_or_null_recurrent d hd).2,
    fun x => source_lattice_walk_period_two d hd x,
    (source_lattice_walk_parity_and_odd_returns d hd).1⟩
  intro μ hμ
  obtain ⟨c, hc0, hct, rfl⟩ := (source_lattice_walk_invariant_measures_eq_counting_multiples d hd μ).1 hμ
  exact (hcount c hc0 hct).2

end ProSto.Markov
