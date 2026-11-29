import Mathlib
import ProSto.Basics.UniformIntegrabilityValleePoussin

/-!
# Source construction in the de la Vallée Poussin criterion

Formalization of the construction in `ch-rappels.tex`, theorem `ui`, proof
(i) → (iii), lines 744–778. Thresholds are selected from the uniform tail
criterion and made increasing by the recursive maxima used below. The
potential is the source's sum of positive parts. This module proves its
finite-valued realization, the ENNReal/NNReal tsum identity, the ratio identity
and monotone-convergence argument for superlinearity, convexity, the quadratic
upper bound, and the uniform integral estimate. The separate assembly module
connects these results to the course's criterion.
-/

open MeasureTheory Set
open Filter
open scoped ENNReal

namespace ProSto.Basics.UIValleePoussinConstruction

variable {Ω ι : Type*} [MeasurableSpace Ω]

noncomputable def tailIntegral (μ : Measure Ω) (X : Ω → NNReal) (R : NNReal) : ENNReal :=
  ∫⁻ ω, (if R ≤ X ω then (X ω : ENNReal) else 0) ∂μ

def TailCriterion (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  ∀ ε : NNReal, 0 < ε → ∃ R : NNReal, ∀ i, tailIntegral μ (X i) R ≤ ε

private noncomputable def err (n : ℕ) : ENNReal := (2⁻¹ : ENNReal) ^ (n + 1)

private theorem err_pos (n : ℕ) : err n ≠ 0 := by
  simp [err]

private theorem err_top (n : ℕ) : err n ≠ ∞ := by
  simp [err]

private theorem err_tsum : (∑' n, err n) = 1 := by
  simp_rw [err]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private noncomputable def errNN (n : ℕ) : NNReal := (err n).toNNReal

private theorem errNN_pos (n : ℕ) : 0 < errNN n := by
  dsimp [errNN]
  exact ENNReal.toNNReal_pos (err_pos n) (err_top n)

private theorem errNN_coe (n : ℕ) : (errNN n : ENNReal) = err n := by
  exact ENNReal.coe_toNNReal (err_top n)

private theorem tailIntegral_mono {μ : Measure Ω} {X : Ω → NNReal} {R S : NNReal}
    (hRS : R ≤ S) : tailIntegral μ X S ≤ tailIntegral μ X R := by
  unfold tailIntegral
  apply lintegral_mono
  intro ω
  by_cases hS : S ≤ X ω
  · have hR : R ≤ X ω := le_trans hRS hS
    simp [hS, hR]
  · simp [hS]

/-- For each geometric tail tolerance, choose a threshold directly from the
tail criterion. -/
private noncomputable def rawThreshold (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) (n : ℕ) : NNReal :=
  Classical.choose (hT (errNN n) (errNN_pos n))

private theorem rawThreshold_tail {μ : Measure Ω} {X : ι → Ω → NNReal}
    (hT : TailCriterion μ X) (n : ℕ) (i : ι) :
    tailIntegral μ (X i) (rawThreshold μ X hT n) ≤ err n := by
  have h := (Classical.choose_spec (hT (errNN n) (errNN_pos n))) i
  simpa only [rawThreshold, errNN_coe] using h

/-- Increasing thresholds `xₙ ≥ n+1`, retaining the raw tail threshold at
each index. -/
noncomputable def threshold (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) : ℕ → NNReal :=
  Nat.rec (max 1 (rawThreshold μ X hT 0))
    (fun n prev => max (prev + 1) (max (n + 2) (rawThreshold μ X hT (n + 1))) )

private theorem threshold_zero (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) :
    threshold μ X hT 0 = max 1 (rawThreshold μ X hT 0) := rfl

private theorem threshold_succ (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) (n : ℕ) :
    threshold μ X hT (n + 1) =
      max (threshold μ X hT n + 1) (max (n + 2) (rawThreshold μ X hT (n + 1))) := rfl

theorem threshold_ge_index (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) (n : ℕ) : (n + 1 : NNReal) ≤ threshold μ X hT n := by
  induction n with
  | zero =>
      simp [threshold_zero]
  | succ n ih =>
      rw [threshold_succ]
      have h1 : (n + 2 : NNReal) ≤ max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1)) :=
        le_max_left _ _
      have h2 : max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1)) ≤
          max (threshold μ X hT n + 1)
            (max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1))) := le_max_right _ _
      have hcast : (↑(n + 1) : NNReal) + 1 = (↑n : NNReal) + 2 := by
        exact_mod_cast (show n + 1 + 1 = n + 2 by omega)
      rw [hcast]
      exact le_trans h1 h2

theorem threshold_mono (μ : Measure Ω) (X : ι → Ω → NNReal)
    (hT : TailCriterion μ X) : Monotone (threshold μ X hT) := by
  intro m n hmn
  exact monotone_nat_of_le_succ (fun n => by
    rw [threshold_succ]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)) hmn

theorem threshold_tail {μ : Measure Ω} {X : ι → Ω → NNReal}
    (hT : TailCriterion μ X) (n : ℕ) (i : ι) :
    tailIntegral μ (X i) (threshold μ X hT n) ≤ err n := by
  have hraw : rawThreshold μ X hT n ≤ threshold μ X hT n := by
    induction n with
    | zero =>
        simp [threshold_zero]
    | succ n ih =>
        rw [threshold_succ]
        have h1 : rawThreshold μ X hT (n + 1) ≤
            max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1)) := le_max_right _ _
        have h2 : max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1)) ≤
            max (threshold μ X hT n + 1)
              (max (n + 2 : NNReal) (rawThreshold μ X hT (n + 1))) := le_max_right _ _
        exact le_trans h1 h2
  exact le_trans (tailIntegral_mono hraw) (rawThreshold_tail hT n i)

/-- One translated ReLU term. On `NNReal`, truncated subtraction is precisely
the positive part `(x - a)₊`. -/
def reLUTerm (x a : NNReal) : NNReal := x - a

/-- NNReal-valued version of the source potential. Its defining tsum agrees
with a finite sum at every point because the thresholds tend to infinity. -/
noncomputable def sourcePotentialNN (τ : ℕ → NNReal) (x : NNReal) : NNReal :=
  ∑' n, reLUTerm x (τ n)

/-- The source potential `φ(x) = ∑ₙ (x - xₙ)₊`, with `xₙ` indexed from
`m = n+1` in the lecture notes. -/
noncomputable def sourcePotential (τ : ℕ → NNReal) (x : NNReal) : ENNReal :=
  ∑' n, (reLUTerm x (τ n) : ENNReal)

/-- Only finitely many translated ReLU terms are nonzero at a fixed point.
This follows exactly from `τₙ ≥ n+1` and the Archimedean property. -/
theorem reLUTerm_finiteSupport (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal) :
    ∃ N : ℕ, ∀ n ∉ Finset.range N, reLUTerm x (τ n) = 0 := by
  obtain ⟨N, hxN⟩ := exists_nat_gt x
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : N ≤ n := by
    have hn' : ¬ n < N := by simpa using hn
    omega
  have hcast : (N : NNReal) ≤ (n + 1 : NNReal) := by
    exact_mod_cast Nat.le_trans hNn (Nat.le_succ n)
  have hle : x ≤ τ n := le_trans (le_of_lt hxN) (le_trans hcast (hτ n))
  exact tsub_eq_zero_of_le hle

theorem sourcePotentialNN_summable (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal) :
    Summable (fun n => reLUTerm x (τ n)) := by
  obtain ⟨N, hN⟩ := reLUTerm_finiteSupport τ hτ x
  exact summable_of_ne_finset_zero hN

/-- The ratio of one positive-part term is exactly the positive part of
`1 - a/x`, represented by its two order cases. -/
noncomputable def reLUTermRatio (x a : NNReal) : NNReal :=
  if a ≤ x then 1 - a / x else 0

private theorem reLUTerm_div_eq_ratio {x a : NNReal} (hx : 0 < x) :
    reLUTerm x a / x = reLUTermRatio x a := by
  by_cases ha : a ≤ x
  · have hav : a / x ≤ 1 := (div_le_one hx).2 ha
    have hleft : (x - a) / x + a / x = 1 := by
      rw [← add_div, tsub_add_cancel_of_le ha, div_self hx.ne']
    have hright : (1 - a / x) + a / x = 1 := tsub_add_cancel_of_le hav
    simp only [reLUTermRatio, ha, reLUTerm]
    exact add_right_cancel (hleft.trans hright.symm)
  · have hzero : x - a = 0 := tsub_eq_zero_of_le (le_of_not_ge ha)
    simp [reLUTermRatio, reLUTerm, ha, hzero]

/-- The course's ratio identity `φ(x)/x = Σ (1−xₙ/x)₊`, written with the
positive part represented by `reLUTermRatio`. -/
theorem sourcePotentialNN_ratio_eq (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) {x : NNReal} (hx : 0 < x) :
    sourcePotentialNN τ x / x = ∑' n, reLUTermRatio x (τ n) := by
  have hs := sourcePotentialNN_summable τ hτ x
  have hratio : Summable (fun n => reLUTermRatio x (τ n)) :=
    (hs.mul_right x⁻¹).congr fun n => by
      rw [← div_eq_mul_inv, reLUTerm_div_eq_ratio hx]
  unfold sourcePotentialNN
  rw [div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [← div_eq_mul_inv, reLUTerm_div_eq_ratio hx]

private theorem reLUTermRatio_summable (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal) (hx : 0 < x) :
    Summable (fun n => reLUTermRatio x (τ n)) := by
  have hs := sourcePotentialNN_summable τ hτ x
  exact (hs.mul_right x⁻¹).congr fun n => by
    rw [← div_eq_mul_inv, reLUTerm_div_eq_ratio hx]

private theorem reLUTermRatio_mono {x y a : NNReal} (hxy : x ≤ y) :
    reLUTermRatio x a ≤ reLUTermRatio y a := by
  by_cases hax : a ≤ x
  · have hay : a ≤ y := le_trans hax hxy
    by_cases hx : x = 0
    · subst x
      have ha : a = 0 := le_antisymm hax bot_le
      subst a
      by_cases hy : y = 0
      · simp [reLUTermRatio, hy]
      · simp [reLUTermRatio]
    · have hxpos : 0 < x := lt_of_le_of_ne (show (0 : NNReal) ≤ x from bot_le) (Ne.symm hx)
      have hdiv : a / y ≤ a / x := div_le_div_of_nonneg_left (by positivity) hxpos hxy
      simp only [reLUTermRatio, hax, hay]
      exact tsub_le_tsub_left hdiv 1
  · simp [reLUTermRatio, hax]

private theorem reLUTermRatio_tendsto_one (a : NNReal) :
    Tendsto (fun k : ℕ => (reLUTermRatio (k + 1) a : ENNReal))
      atTop (nhds 1) := by
  have hsucc : Tendsto (fun k : ℕ => k + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, ?_⟩
    intro k hk
    omega
  have hcast : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : NNReal)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsucc
  have hdiv : Tendsto (fun k : ℕ => a / ((k + 1 : ℕ) : NNReal)) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat a).comp hsucc
  have hsub : Tendsto (fun k : ℕ => 1 - a / ((k + 1 : ℕ) : NNReal))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdiv
  have heq : (fun k : ℕ => (reLUTermRatio (k + 1) a : ENNReal)) =ᶠ[atTop]
      (fun k => ((1 - a / ((k + 1 : ℕ) : NNReal) : NNReal) : ENNReal)) := by
    filter_upwards [hcast.eventually_ge_atTop a] with k hk
    have hk' : a ≤ (k : NNReal) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hk
    simp [reLUTermRatio, hk', ENNReal.coe_sub, ENNReal.coe_div]
  exact Filter.Tendsto.congr' heq.symm
    ((ENNReal.continuous_coe.tendsto (1 : NNReal)).comp hsub)

/-- Monotone convergence for the source ratio series. At each fixed m the
term `(1−τ_m/x)₊` increases to 1; integrating over counting measure gives
the diverging limit `∑ₘ 1`. -/
theorem sourceRatioSeries_tendsto_top (τ : ℕ → NNReal) :
    Tendsto (fun k : ℕ => ∑' n, (reLUTermRatio (k + 1) (τ n) : ENNReal))
      atTop (nhds ∞) := by
  let f : ℕ → ℕ → ENNReal := fun k n => (reLUTermRatio (k + 1) (τ n) : ENNReal)
  have hf : ∀ k, AEMeasurable (f k) Measure.count := by
    intro k
    exact (Measurable.of_discrete).aemeasurable
  have hmono : ∀ᵐ n ∂Measure.count, Monotone (fun k => f k n) := by
    filter_upwards [] with n
    intro k l hkl
    exact ENNReal.coe_le_coe.mpr (reLUTermRatio_mono (by exact_mod_cast Nat.succ_le_succ hkl))
  have hpoint : ∀ᵐ n ∂Measure.count, Tendsto (fun k => f k n) atTop (nhds 1) := by
    filter_upwards [] with n
    simpa [f] using reLUTermRatio_tendsto_one (τ n)
  have hMCT := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    hf hmono hpoint
  have hcount : (∫⁻ n : ℕ, (1 : ENNReal) ∂Measure.count) = ∞ := by
    rw [lintegral_const, Measure.count_apply MeasurableSet.univ]
    simp
  have hseries : Tendsto (fun k : ℕ => ∑' n, f k n) atTop (nhds ∞) := by
    simpa [f, MeasureTheory.lintegral_count, hcount] using hMCT
  simpa [f] using hseries

/-- Quantitative superlinear growth in the exact `x ≤ c φ(x)` form used by
the Vallée–Poussin criterion. -/
theorem sourcePotentialNN_superlinear (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) :
    ∀ c : NNReal, 0 < c → ∃ R : NNReal, ∀ x, R ≤ x →
      x ≤ c * sourcePotentialNN τ x := by
  intro c hc
  have hMCT := sourceRatioSeries_tendsto_top τ
  have hIoi : Set.Ioi (1 / c : ENNReal) ∈ nhds ∞ :=
    Ioi_mem_nhds (ENNReal.div_lt_top ENNReal.one_ne_top
      (ENNReal.coe_ne_zero.mpr hc.ne'))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hMCT.eventually hIoi)
  let n : ℕ := K + 1
  have hnpos : 0 < n := by dsimp [n]; omega
  let x₀ : NNReal := n
  have hx₀pos : 0 < x₀ := by
    dsimp [x₀]
    exact_mod_cast hnpos
  have hlarge : (1 / c : ENNReal) ≤
      ∑' m, (reLUTermRatio x₀ (τ m) : ENNReal) := by
    have hstrict := hK K le_rfl
    simpa [x₀, n] using hstrict.le
  refine ⟨x₀, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le hx₀pos hx
  have hratioMono :
      (∑' m, (reLUTermRatio x₀ (τ m) : ENNReal)) ≤
        ∑' m, (reLUTermRatio x (τ m) : ENNReal) :=
    ENNReal.tsum_le_tsum fun m =>
      ENNReal.coe_le_coe.mpr (reLUTermRatio_mono hx)
  have hratioX : (1 / c : ENNReal) ≤
      (sourcePotentialNN τ x / x : NNReal) := by
    have hsumX : (∑' m, (reLUTermRatio x (τ m) : ENNReal)) =
        ((sourcePotentialNN τ x / x : NNReal) : ENNReal) := by
      rw [sourcePotentialNN_ratio_eq τ hτ hxpos]
      exact (ENNReal.coe_tsum (reLUTermRatio_summable τ hτ x hxpos)).symm
    rw [← hsumX]
    exact le_trans hlarge hratioMono
  have hratioX' : ((1 / c : NNReal) : ENNReal) ≤
      (sourcePotentialNN τ x / x : NNReal) := by
    rw [ENNReal.coe_div hc.ne']
    exact hratioX
  have hdiv := (le_div_iff₀ hxpos).1 (ENNReal.coe_le_coe.mp hratioX')
  have hcancel : c * ((1 / c : NNReal) * x) = x := by field_simp [hc.ne']
  calc
    x = c * ((1 / c : NNReal) * x) := hcancel.symm
    _ ≤ c * sourcePotentialNN τ x := by
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- Convexity on the nonnegative half-line, expressed with nonnegative
weights `t` and `1-t`. This avoids changing the source domain `R₊`. -/
def ConvexNNReal (f : NNReal → NNReal) : Prop :=
  ∀ t x y : NNReal, t ≤ 1 →
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

private theorem reLUTerm_add_ge (x a : NNReal) :
    x ≤ reLUTerm x a + a := by
  by_cases ha : a ≤ x
  · change x ≤ x - a + a
    exact le_of_eq (tsub_add_cancel_of_le ha).symm
  · have hxa : x ≤ a := le_of_not_ge ha
    have hzero : reLUTerm x a = 0 := by
      exact tsub_eq_zero_of_le hxa
    simpa [hzero] using hxa

private theorem reLUTerm_convex (a t x y : NNReal) (ht : t ≤ 1) :
    reLUTerm (t * x + (1 - t) * y) a ≤
      t * reLUTerm x a + (1 - t) * reLUTerm y a := by
  let z : NNReal := t * x + (1 - t) * y
  let v : NNReal := t * reLUTerm x a + (1 - t) * reLUTerm y a
  have hweight : t + (1 - t) = 1 := by
    rw [add_comm]
    exact tsub_add_cancel_of_le ht
  have hmix : z ≤ t * (reLUTerm x a + a) + (1 - t) * (reLUTerm y a + a) := by
    dsimp [z]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (reLUTerm_add_ge x a) (by positivity))
      (mul_le_mul_of_nonneg_left (reLUTerm_add_ge y a) (by positivity))
  have hmix' : t * (reLUTerm x a + a) + (1 - t) *
      (reLUTerm y a + a) = v + a := by
    dsimp [v]
    calc
      t * (reLUTerm x a + a) + (1 - t) * (reLUTerm y a + a) =
          t * reLUTerm x a + (1 - t) * reLUTerm y a +
            (t + (1 - t)) * a := by ring
      _ = t * reLUTerm x a + (1 - t) * reLUTerm y a + a := by rw [hweight, one_mul]
  have hz : z ≤ v + a := hmix.trans_eq hmix'
  exact (tsub_le_iff_right).2 (by simpa [z, v, add_comm, add_left_comm, add_assoc] using hz)

/-- Convexity is preserved by the source's countable sum. The series are
summable because each point has finite support, proved above. -/
theorem sourcePotentialNN_convex (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) :
    ConvexNNReal (sourcePotentialNN τ) := by
  intro t x y ht
  let z : NNReal := t * x + (1 - t) * y
  have hzsum := sourcePotentialNN_summable τ hτ z
  have hxsum := sourcePotentialNN_summable τ hτ x
  have hysum := sourcePotentialNN_summable τ hτ y
  have hleft : Summable (fun n => reLUTerm z (τ n)) := hzsum
  have hright : Summable (fun n =>
      t * reLUTerm x (τ n) + (1 - t) * reLUTerm y (τ n)) :=
    (hxsum.mul_left t).add (hysum.mul_left (1 - t))
  have hterm (n : ℕ) : reLUTerm z (τ n) ≤
      t * reLUTerm x (τ n) + (1 - t) * reLUTerm y (τ n) := by
    exact reLUTerm_convex (τ n) t x y ht
  have htsum := Summable.tsum_le_tsum hterm hleft hright
  have hsumEq :
      (∑' n, (t * reLUTerm x (τ n) + (1 - t) * reLUTerm y (τ n))) =
        t * sourcePotentialNN τ x + (1 - t) * sourcePotentialNN τ y := by
    rw [Summable.tsum_add (hxsum.mul_left t) (hysum.mul_left (1 - t))]
    rw [tsum_mul_left, tsum_mul_left]
    rfl
  change (∑' n, reLUTerm z (τ n)) ≤
      t * sourcePotentialNN τ x + (1 - t) * sourcePotentialNN τ y
  exact htsum.trans_eq hsumEq

/-- The stronger floor-index support property used in the source to control
the potential by `x²`. -/
theorem reLUTerm_eq_zero_after_floor (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal)
    {n : ℕ} (hn : n ∉ Finset.range ⌊x⌋₊) : reLUTerm x (τ n) = 0 := by
  have hnot : ¬ n < ⌊x⌋₊ := by simpa using hn
  have hnfloor : ⌊x⌋₊ ≤ n := Nat.le_of_not_gt hnot
  have hcast : (⌊x⌋₊ + 1 : NNReal) ≤ (n + 1 : NNReal) := by
    exact_mod_cast Nat.add_le_add_right hnfloor 1
  have hlt : x < (n + 1 : NNReal) := lt_of_lt_of_le (Nat.lt_floor_add_one x) hcast
  exact tsub_eq_zero_of_le (le_trans hlt.le (hτ n))

/-- The source construction has at most `floor x` nonzero summands, each at
most x, so `φ(x) ≤ x²`. -/
theorem sourcePotentialNN_le_sq (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal) :
    sourcePotentialNN τ x ≤ x * x := by
  have hzero : ∀ n ∉ Finset.range ⌊x⌋₊, reLUTerm x (τ n) = 0 :=
    fun n hn => reLUTerm_eq_zero_after_floor τ hτ x hn
  have hsum : sourcePotentialNN τ x =
      ∑ n ∈ Finset.range ⌊x⌋₊, reLUTerm x (τ n) := by
    rw [sourcePotentialNN]
    exact tsum_eq_sum hzero
  calc
    sourcePotentialNN τ x = ∑ n ∈ Finset.range ⌊x⌋₊, reLUTerm x (τ n) := hsum
    _ ≤ ∑ n ∈ Finset.range ⌊x⌋₊, x := by
      apply Finset.sum_le_sum
      intro n hn
      exact tsub_le_self
    _ = (⌊x⌋₊ : NNReal) * x := by simp [Finset.sum_const, Finset.card_range]
    _ ≤ x * x := by gcongr; exact Nat.floor_le (show 0 ≤ x by positivity)

/-- Pointwise identification of the two formulations of the source sum.
The NNReal tsum is finite because of finite support, and coercion to ENNReal
commutes with that summation. -/
theorem sourcePotential_eq_coe_nnreal (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) (x : NNReal) :
    sourcePotential τ x = (sourcePotentialNN τ x : ENNReal) := by
  rw [sourcePotential, sourcePotentialNN]
  exact (ENNReal.coe_tsum (sourcePotentialNN_summable τ hτ x)).symm

theorem sourcePotential_measurable (τ : ℕ → NNReal) :
    Measurable (sourcePotential τ) := by
  exact Measurable.tsum (fun n =>
    Measurable.coe_nnreal_ennreal (measurable_id.sub measurable_const))

private theorem reLUTerm_mono {x y a : NNReal} (hxy : x ≤ y) :
    reLUTerm x a ≤ reLUTerm y a := by
  exact tsub_le_tsub_right hxy a

/-- Every finite term is increasing, so the nonnegative tsum is increasing. -/
theorem sourcePotential_monotone (τ : ℕ → NNReal) : Monotone (sourcePotential τ) := by
  intro x y hxy
  unfold sourcePotential
  exact ENNReal.tsum_le_tsum fun n => ENNReal.coe_le_coe.mpr (reLUTerm_mono hxy)

/-- Measurability of the NNReal-valued potential. -/
theorem sourcePotentialNN_measurable (τ : ℕ → NNReal) :
    Measurable (sourcePotentialNN τ) := by
  exact Measurable.tsum (fun n =>
    (measurable_id.sub measurable_const))

/-- Monotonicity of the finite-valued potential under a threshold sequence
that tends to infinity. -/
theorem sourcePotentialNN_monotone (τ : ℕ → NNReal)
    (hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n) :
    Monotone (sourcePotentialNN τ) := by
  intro x y hxy
  exact Summable.tsum_le_tsum
    (fun n => reLUTerm_mono hxy)
    (sourcePotentialNN_summable τ hτ x)
    (sourcePotentialNN_summable τ hτ y)

theorem sourcePotential_integral_le_one
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (hXmeas : ∀ i, Measurable (X i)) (hT : TailCriterion μ X) (i : ι) :
    ∫⁻ ω, (sourcePotential (threshold μ X hT) (X i ω)) ∂μ ≤ 1 := by
  have htermMeas (n : ℕ) :
      Measurable (fun ω => (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal)) := by
    exact Measurable.coe_nnreal_ennreal
      ((measurable_id.sub measurable_const).comp (hXmeas i))
  have hpoint (n : ℕ) (ω : Ω) :
      (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal) ≤
        (if threshold μ X hT n ≤ X i ω then (X i ω : ENNReal) else 0) := by
    by_cases hω : threshold μ X hT n ≤ X i ω
    · simp [reLUTerm, hω]
    · have hzero : X i ω - threshold μ X hT n = 0 :=
        tsub_eq_zero_of_le (le_of_not_ge hω)
      simp [reLUTerm, hω, hzero]
  have hmomentTerm (n : ℕ) :
      ∫⁻ ω, (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal) ∂μ ≤ err n := by
    calc
      ∫⁻ ω, (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal) ∂μ ≤
          tailIntegral μ (X i) (threshold μ X hT n) := by
            unfold tailIntegral
            exact lintegral_mono (hpoint n)
      _ ≤ err n := threshold_tail hT n i
  change ∫⁻ ω, (∑' n, (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal)) ∂μ ≤ 1
  rw [lintegral_tsum (fun n => (htermMeas n).aemeasurable)]
  calc
    (∑' n, ∫⁻ ω, (reLUTerm (X i ω) (threshold μ X hT n) : ENNReal) ∂μ) ≤
        ∑' n, err n := ENNReal.tsum_le_tsum hmomentTerm
    _ = 1 := err_tsum

