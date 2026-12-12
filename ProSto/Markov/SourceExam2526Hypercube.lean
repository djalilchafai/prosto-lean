import ProSto.Markov.SourceExam2526StrongStationaryTimes
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.ReversibleFinitePathWeights
import Mathlib.InformationTheory.Hamming
import ProSto.Markov.SourceExam2526CouponCollectorTail

/-!
# Lazy random walk on the hypercube (exam 2025–2026, problem, part 3)

Source: `examen-prosto-2025-2026.tex`, lines 258–280 and solution lines 574–592.
The state space is `E = {0,1}^d`, written `Fin d → ZMod 2`. One step replaces the
coordinate `i` by the bit `b`, with `(i,b)` uniform on `{1,…,d} × {0,1}`
(coordinates `Fin d`). The kernel is defined as the law of one step, and the
source's explicit formula is proved (`exam2526_hc_kernel_formula`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-- One step of the recursion `X_{n+1} = f(X_n, ε_{n+1})`, `ε = (I,B)`:
coordinate `I` is replaced by `B`. -/
def exam2526HcStep {d : ℕ} (x : Fin d → ZMod 2) (e : Fin d × ZMod 2) : Fin d → ZMod 2 :=
  Function.update x e.1 e.2

/-- The transition kernel: the law of one step, `#{(i,b) : f(x,(i,b)) = y} / (2d)`. -/
def exam2526HcKernel (d : ℕ) (x y : Fin d → ZMod 2) : ℝ≥0∞ :=
  ((Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep x e = y)).card : ℝ≥0∞) *
    (2 * (d : ℝ≥0∞))⁻¹

variable {d : ℕ}

theorem exam2526_hc_card_self (x : Fin d → ZMod 2) :
    (Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep x e = x)).card = d := by
  have : Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep x e = x) =
      Finset.univ.image (fun i : Fin d => (i, x i)) := by
    ext ⟨i, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, exam2526HcStep,
      Function.update_eq_self_iff, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨i, rfl, h.symm⟩
    · rintro ⟨j, rfl, h⟩; exact h.symm
  rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp

theorem exam2526_hc_card_one (x y : Fin d → ZMod 2) (h : hammingDist x y = 1) :
    (Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep x e = y)).card = 1 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  have hdiff : ∀ k, x k ≠ y k ↔ k = j := by
    intro k
    have := congrArg (fun s : Finset (Fin d) => k ∈ s) hj
    simpa using this
  rw [Finset.card_eq_one]
  refine ⟨(j, y j), ?_⟩
  ext ⟨i, b⟩
  rw [Finset.mem_filter_univ, Finset.mem_singleton]
  simp only [Prod.mk.injEq, exam2526HcStep]
  constructor
  · intro hu
    have hij : i = j := by
      by_contra hne
      have h1 := congrFun hu j
      rw [Function.update_of_ne (Ne.symm hne)] at h1
      exact ((hdiff j).2 rfl) h1
    subst hij
    exact ⟨rfl, by simpa using congrFun hu i⟩
  · rintro ⟨rfl, rfl⟩
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      by_contra hne
      exact hk ((hdiff k).1 hne)

theorem exam2526_hc_card_zero (x y : Fin d → ZMod 2) (hxy : x ≠ y) (h : hammingDist x y ≠ 1) :
    (Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep x e = y)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, b⟩ _ hu
  simp only [exam2526HcStep] at hu
  have hsub : (Finset.univ.filter (fun k => x k ≠ y k)) ⊆ {i} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Finset.mem_singleton]
    by_contra hne
    exact hk (by rw [← hu, Function.update_of_ne hne])
  have hle : hammingDist x y ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  have hpos : hammingDist x y ≠ 0 := fun h0 => hxy (hammingDist_eq_zero.mp h0)
  omega

/-- Solution, display of lines 579–586: `P(x,y) = 1/(2d)` if `|x-y| = 1`, `1/2` if
`x = y`, `0` otherwise (`|x-y|` is the Hamming, i.e. `ℓ¹`, distance). -/
theorem exam2526_hc_kernel_formula (hd : 1 ≤ d) (x y : Fin d → ZMod 2) :
    exam2526HcKernel d x y =
      if hammingDist x y = 1 then (2 * (d : ℝ≥0∞))⁻¹ else if x = y then 2⁻¹ else 0 := by
  unfold exam2526HcKernel
  by_cases h1 : hammingDist x y = 1
  · rw [ite_eq_left h1, exam2526_hc_card_one x y h1]; simp
  · rw [ite_eq_right h1]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, exam2526_hc_card_self]
      have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
        mul_assoc, ENNReal.inv_mul_cancel hd0 (ENNReal.natCast_ne_top d), mul_one]
    · rw [ite_eq_right hxy, exam2526_hc_card_zero x y hxy h1]; simp

theorem exam2526_hc_kernel_symm (hd : 1 ≤ d) (x y : Fin d → ZMod 2) :
    exam2526HcKernel d x y = exam2526HcKernel d y x := by
  rw [exam2526_hc_kernel_formula hd, exam2526_hc_kernel_formula hd, hammingDist_comm]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem exam2526_hc_kernel_row_sum (hd : 1 ≤ d) (x : Fin d → ZMod 2) :
    ∑' y, exam2526HcKernel d x y = 1 := by
  rw [tsum_fintype]
  unfold exam2526HcKernel
  rw [← Finset.sum_mul, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := exam2526HcStep x) (fun _ _ => Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hd0 : (2 * (d : ℝ≥0∞)) ≠ 0 := by
    have : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact mul_ne_zero two_ne_zero this
  rw [show ((d * 2 : ℕ) : ℝ≥0∞) = 2 * (d : ℝ≥0∞) by push_cast; ring]
  exact ENNReal.mul_inv_cancel hd0 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))

theorem exam2526_hc_kernel_pos_of_step (_hd : 1 ≤ d) (x : Fin d → ZMod 2) (e : Fin d × ZMod 2) :
    0 < exam2526HcKernel d x (exam2526HcStep x e) := by
  unfold exam2526HcKernel
  refine ENNReal.mul_pos ?_ (ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)))
  have : 0 < (Finset.univ.filter (fun e' : Fin d × ZMod 2 =>
      exam2526HcStep x e' = exam2526HcStep x e)).card :=
    Finset.card_pos.mpr ⟨e, by simp⟩
  exact_mod_cast this.ne'

/-- The uniform law on `E` is reversible (the kernel is symmetric), hence invariant. -/
theorem exam2526_hc_uniform_reversible_invariant (hd : 1 ≤ d) :
    SourceDetailedBalance (fun _ : Fin d → ZMod 2 => ((2 : ℝ≥0∞) ^ d)⁻¹) (exam2526HcKernel d) ∧
      InvariantENNWeight (exam2526HcKernel d) (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) ∧
      ∑' _x : Fin d → ZMod 2, ((2 : ℝ≥0∞) ^ d)⁻¹ = 1 := by
  refine ⟨fun x y => by rw [exam2526_hc_kernel_symm hd], fun y => ?_, ?_⟩
  · simp_rw [exam2526_hc_kernel_symm hd _ y]
    rw [ENNReal.tsum_mul_right, exam2526_hc_kernel_row_sum hd, one_mul]
  · rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Irreducibility: one reaches `y` from `x` in `d` steps, fixing coordinate `k`
at step `k` (staying put when it is already correct). -/
theorem exam2526_hc_irreducible (hd : 1 ≤ d) : SourceCycleIrreducible (exam2526HcKernel d) := by
  classical
  refine ⟨⟨fun _ => 0⟩, fun x y => ⟨d, by omega, ?_⟩⟩
  let z : ℕ → Fin d → ZMod 2 := fun k i => if i.val < k then y i else x i
  have hz : ∀ k ≤ d, 0 < countableKernelPower (exam2526HcKernel d) k x (z k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : z 0 = x := by funext i; simp [z]
      rw [this]; simp [countableKernelPower]
    | succ k ih =>
      intro hk
      have hstep : z (k + 1) = exam2526HcStep (z k) (⟨k, by omega⟩, y ⟨k, by omega⟩) := by
        funext i
        simp only [z, exam2526HcStep]
        by_cases hi : i = ⟨k, by omega⟩
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          have : i.val ≠ k := fun h => hi (Fin.ext h)
          by_cases h1 : i.val < k
          · simp [h1, show i.val < k + 1 by omega]
          · simp [h1, show ¬ i.val < k + 1 by omega]
      have h1 := exam2526_hc_kernel_pos_of_step hd (z k) (⟨k, by omega⟩, y ⟨k, by omega⟩)
      rw [← hstep, ← countableKernelPower_one (exam2526HcKernel d)] at h1
      exact countableKernelPower_pos_concat _ k 1 x (z k) (z (k + 1)) (ih (by omega)) h1
  have : z d = y := by funext i; simp [z, i.isLt]
  rw [← this]; exact hz d le_rfl

/-- Aperiodicity: the diagonal of the kernel is positive (the walk is lazy), so
every state has period `1`. -/
theorem exam2526_hc_aperiodic (hd : 1 ≤ d) (x : Fin d → ZMod 2) :
    0 < exam2526HcKernel d x x ∧
      sourceKernelPeriod (fun a b => (exam2526HcKernel d a b).toReal) x = 1 := by
  have hpos : 0 < exam2526HcKernel d x x := by
    have := exam2526_hc_kernel_pos_of_step hd x (⟨0, by omega⟩, x ⟨0, by omega⟩)
    simpa [exam2526HcStep] using this
  refine ⟨hpos, ?_⟩
  set K := fun a b : Fin d → ZMod 2 => (exam2526HcKernel d a b).toReal
  have hfin : exam2526HcKernel d x x ≠ ⊤ := by
    have := exam2526_hc_kernel_row_sum hd x
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (this ▸ ENNReal.le_tsum x)
  have hKx : 0 < K x x := ENNReal.toReal_pos hpos.ne' hfin
  have loop : 1 ∈ PositiveRealReturnTime K x :=
    ⟨by decide, by simpa [realKernelPower, realKernelComp] using hKx⟩
  exact Nat.eq_one_of_dvd_one
    ((sourceKernelPeriod_gcd_of_nonempty K x ⟨1, loop⟩ _).mpr dvd_rfl _ loop)


/-!
## The chain and its strong stationary time

# Lazy random walk on the hypercube: the chain and its strong stationary time

Source: `examen-prosto-2025-2026.tex`, problem part 3, lines 258–283, solution
lines 574–599.

Model (lines 261–275): `(I_n)_{n≥1}` i.i.d. uniform on `{1,…,d}`, `(B_n)_{n≥1}`
i.i.d. uniform on `{0,1}`, `X_0` on `E = {0,1}^d`, with `X_0`, `(I_n)`, `(B_n)`
independent (written as `X_0 ⊥ ((I_n),(B_n))` and `(I_n) ⊥ (B_n)`), and
`X_{n+1,i} = X_{n,i}` if `i ≠ I_{n+1}`, `B_{n+1}` if `i = I_{n+1}`.
Indexing: `I k`, `B k` stand for `I_{k+1}`, `B_{k+1}`; coordinates are `Fin d`.
The filtration is `ℱ_n = σ(X_0, I_1,…,I_n, B_1,…,B_n)`.
-/

/-- The hypercube model of part 3 of the problem. -/
structure Exam2526HypercubeModel (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  X0 : Ω → Fin d → ZMod 2
  I : ℕ → Ω → Fin d
  B : ℕ → Ω → ZMod 2
  mX0 : Measurable X0
  mI : ∀ k, Measurable (I k)
  mB : ∀ k, Measurable (B k)
  indI : iIndepFun I P
  unifI : ∀ k i, P (I k ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹
  indB : iIndepFun B P
  unifB : ∀ k b, P (B k ⁻¹' {b}) = 2⁻¹
  ind0 : IndepFun X0 (fun ω => ((fun k => I k ω), (fun k => B k ω))) P
  indIB : IndepFun (fun ω k => I k ω) (fun ω k => B k ω) P

/-- A stopping time `T`, finite a.s., with `P(T = k, X_k = y) = P(T = k) μ(y)` for every
`k ∈ ℕ` and `y`, is a strong stationary time (`T ⊥ X_T`, `X_T ∼ μ`). -/
theorem exam2526_tfs_of_slices {Ω E : Type*} {mΩ : MeasurableSpace Ω} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E)
    (μ : E → ℝ≥0∞) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hX : ∀ n y, MeasurableSet {ω | X n ω = y}) (hfin : ρ {ω | T ω = ⊤} = 0)
    (hslice : ∀ (k : ℕ) y, ρ ({ω | T ω = k} ∩ {ω | X k ω = y}) = ρ {ω | T ω = k} * μ y) :
    Exam2526StrongStationaryTime ρ ℱ X μ T := by
  have hTk : ∀ k : ℕ, MeasurableSet {ω | T ω = k} := fun k => ℱ.le k _ (hT.measurableSet_eq k)
  have hTtop' : {ω | T ω = ⊤} = (⋃ k : ℕ, {ω | T ω = k})ᶜ := by
    ext ω; cases h : T ω <;> simp [h]
  have hTtop : MeasurableSet {ω | T ω = ⊤} := by
    rw [hTtop']; exact (MeasurableSet.iUnion hTk).compl
  have hTm : Measurable T := by
    refine measurable_to_countable' (fun t => ?_)
    cases t with
    | top => exact hTtop
    | coe k => exact hTk k
  set Y := stoppedValue X T with hY
  have hYk : ∀ (k : ℕ) y, {ω | T ω = k} ∩ Y ⁻¹' {y} = {ω | T ω = k} ∩ {ω | X k ω = y} := by
    intro k y; ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hY,
      stoppedValue]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; exact h2⟩
  have hYdec : ∀ y, Y ⁻¹' {y} = (⋃ k : ℕ, {ω | T ω = k} ∩ {ω | X k ω = y}) ∪
      ({ω | T ω = ⊤} ∩ Y ⁻¹' {y}) := by
    intro y; ext ω
    simp only [Set.mem_union, Set.mem_iUnion, ← hYk]
    constructor
    · intro h
      cases hω : T ω with
      | top => exact Or.inr ⟨hω, h⟩
      | coe k => exact Or.inl ⟨k, hω, h⟩
    · rintro (⟨k, _, h⟩ | ⟨_, h⟩) <;> exact h
  have hYtop : ∀ y, {ω | T ω = ⊤} ∩ Y ⁻¹' {y} = {ω | T ω = ⊤} ∩
      {ω | X (⊤ : WithTop ℕ).untopA ω = y} := by
    intro y; ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hY,
      stoppedValue]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; exact h2⟩
  have hYm : Measurable Y := by
    refine measurable_to_countable' (fun y => ?_)
    rw [hYdec y, hYtop y]
    exact (MeasurableSet.iUnion (fun k => (hTk k).inter (hX k y))).union (hTtop.inter (hX _ y))
  have hdisj : ∀ y, Pairwise (Function.onFun Disjoint
      (fun k : ℕ => {ω | T ω = k} ∩ {ω | X k ω = y})) := by
    intro y a b hab
    refine Set.disjoint_left.mpr (fun ω ha hb => hab ?_)
    exact Nat.cast_injective (ha.1.symm.trans hb.1)
  have hsumT : ∑' k : ℕ, ρ {ω | T ω = k} = 1 := by
    rw [← measure_iUnion (fun a b hab => Set.disjoint_left.mpr (fun ω ha hb =>
      hab (Nat.cast_injective ((Set.mem_ofPred_eq.mp ha).symm.trans hb)))) hTk]
    have := measure_compl (MeasurableSet.iUnion hTk) (measure_ne_top ρ _)
    rw [← hTtop', hfin, measure_univ] at this
    have h2 := prob_le_one (μ := ρ) (s := ⋃ k : ℕ, {ω | T ω = k})
    rw [eq_comm, tsub_eq_zero_iff_le] at this
    exact le_antisymm h2 this
  have hlaw : ∀ y, ρ (Y ⁻¹' {y}) = μ y := by
    intro y
    have hnull : ρ ({ω | T ω = ⊤} ∩ Y ⁻¹' {y}) = 0 := measure_mono_null Set.inter_subset_left hfin
    have hU : ρ (Y ⁻¹' {y}) = ρ (⋃ k : ℕ, {ω | T ω = k} ∩ {ω | X k ω = y}) := by
      rw [hYdec y]
      refine le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hU, measure_iUnion (hdisj y) (fun k => (hTk k).inter (hX k y))]
    simp_rw [hslice]
    rw [ENNReal.tsum_mul_right, hsumT, one_mul]
  refine ⟨hT, ?_, ?_, hlaw⟩
  · rw [ae_iff]; simpa using hfin
  · rw [indepFun_iff_map_prod_eq_prod_map_map hTm.aemeasurable hYm.aemeasurable]
    refine Measure.ext_of_singleton (fun ty => ?_)
    obtain ⟨t, y⟩ := ty
    rw [← Set.singleton_prod_singleton,
      Measure.map_apply (hTm.prodMk hYm) ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      Measure.prod_prod, Measure.map_apply hTm (measurableSet_singleton _),
      Measure.map_apply hYm (measurableSet_singleton _), hlaw]
    have hpre : (fun ω => (T ω, Y ω)) ⁻¹' ({t} ×ˢ {y}) = {ω | T ω = t} ∩ Y ⁻¹' {y} := by
      ext ω; simp
    rw [hpre]
    cases t with
    | top =>
      rw [show T ⁻¹' {⊤} = {ω | T ω = ⊤} from rfl, hfin, zero_mul]
      exact measure_mono_null Set.inter_subset_left hfin
    | coe k =>
      exact (congrArg ρ (hYk k y)).trans (hslice k y)

namespace Exam2526HypercubeModel

variable {Ω : Type*} [MeasurableSpace Ω] (M : Exam2526HypercubeModel Ω d)

/-- The chain `X_n`. -/
def X (M : Exam2526HypercubeModel Ω d) : ℕ → Ω → Fin d → ZMod 2
  | 0 => M.X0
  | n + 1 => fun ω => exam2526HcStep (X M n ω) (M.I n ω, M.B n ω)

/-- The observed drivers up to time `n`: `(X_0, I_1,…,I_n, B_1,…,B_n)`. -/
def pre (n : ℕ) (ω : Ω) : (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2) :=
  (M.X0 ω, fun k => M.I k ω, fun k => M.B k ω)

theorem measurable_pre (n : ℕ) : Measurable (M.pre n) :=
  M.mX0.prodMk ((measurable_pi_iff.mpr (fun k : Fin n => M.mI k)).prodMk
    (measurable_pi_iff.mpr (fun k : Fin n => M.mB k)))

/-- The deterministic map giving `X_n` from the drivers. -/
def G : (n : ℕ) → (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2) → Fin d → ZMod 2
  | 0, p => p.1
  | n + 1, p => exam2526HcStep (G n (p.1, Fin.init p.2.1, Fin.init p.2.2))
      (p.2.1 (Fin.last n), p.2.2 (Fin.last n))

theorem X_eq_G (n : ℕ) (ω : Ω) : M.X n ω = G n (M.pre n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change exam2526HcStep (M.X n ω) (M.I n ω, M.B n ω) = _
    rw [ih]; rfl

/-- `ℱ_n = σ(X_0, I_1,…,I_n, B_1,…,B_n)`. -/
def filtration : Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap (M.pre n) inferInstance
  mono' := by
    intro n m hnm s hs
    rw [MeasurableSpace.measurableSet_comap] at hs ⊢
    obtain ⟨S, -, rfl⟩ := hs
    let r : (Fin d → ZMod 2) × (Fin m → Fin d) × (Fin m → ZMod 2) →
        (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2) :=
      fun p => (p.1, fun k => p.2.1 (Fin.castLE hnm k), fun k => p.2.2 (Fin.castLE hnm k))
    refine ⟨r ⁻¹' S, measurable_of_countable r (MeasurableSet.of_discrete), ?_⟩
    rfl
  le' n := by
    intro s hs
    rw [MeasurableSpace.measurableSet_comap] at hs
    obtain ⟨S, -, rfl⟩ := hs
    exact M.measurable_pre n (MeasurableSet.of_discrete)

theorem measurableSet_filtration_pre (n : ℕ) (S : Set ((Fin d → ZMod 2) × (Fin n → Fin d) ×
    (Fin n → ZMod 2))) : MeasurableSet[M.filtration n] (M.pre n ⁻¹' S) :=
  ⟨S, MeasurableSet.of_discrete, rfl⟩

theorem cyl_I (n : ℕ) (ι : Fin n → Fin d) :
    M.P {ω | ∀ k : Fin n, M.I k ω = ι k} = ((d : ℝ≥0∞)⁻¹) ^ n := by
  let sets : ℕ → Set (Fin d) := fun k => if h : k < n then {ι ⟨k, h⟩} else Set.univ
  have hset : {ω | ∀ k : Fin n, M.I k ω = ι k} = ⋂ k ∈ Finset.range n, M.I k ⁻¹' sets k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, sets]
    constructor
    · intro h k hk; rw [dite_eq_left hk]; exact h ⟨k, hk⟩
    · intro h k; have := h k.val k.isLt; rw [dite_eq_left k.isLt] at this; exact this
  rw [hset, M.indI.measure_inter_preimage_eq_mul (Finset.range n)
    (fun k _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (g := fun _ => (d : ℝ≥0∞)⁻¹)]
  · simp
  · intro k hk
    simp only [sets, dite_eq_left (Finset.mem_range.mp hk)]
    exact M.unifI k _

theorem cyl_B (n : ℕ) (β : Fin n → ZMod 2) :
    M.P {ω | ∀ k : Fin n, M.B k ω = β k} = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  let sets : ℕ → Set (ZMod 2) := fun k => if h : k < n then {β ⟨k, h⟩} else Set.univ
  have hset : {ω | ∀ k : Fin n, M.B k ω = β k} = ⋂ k ∈ Finset.range n, M.B k ⁻¹' sets k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, sets]
    constructor
    · intro h k hk; rw [dite_eq_left hk]; exact h ⟨k, hk⟩
    · intro h k; have := h k.val k.isLt; rw [dite_eq_left k.isLt] at this; exact this
  rw [hset, M.indB.measure_inter_preimage_eq_mul (Finset.range n)
    (fun k _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ≥0∞)⁻¹)]
  · simp
  · intro k hk
    simp only [sets, dite_eq_left (Finset.mem_range.mp hk)]
    exact M.unifB k _

/-- Atoms of the driver vector: `P(X_0=x_0, I=ι, B=β) = P(X_0=x_0) (2d)^{-n}`. -/
theorem atom (n : ℕ) (p : (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2)) :
    M.P (M.pre n ⁻¹' {p}) = M.P (M.X0 ⁻¹' {p.1}) * ((2 * (d : ℝ≥0∞))⁻¹) ^ n := by
  obtain ⟨x0, ι, β⟩ := p
  let C : Set ((ℕ → Fin d) × (ℕ → ZMod 2)) :=
    {s : ℕ → Fin d | ∀ k : Fin n, s k = ι k} ×ˢ {s : ℕ → ZMod 2 | ∀ k : Fin n, s k = β k}
  have hCm : MeasurableSet C := by
    refine MeasurableSet.prod ?_ ?_
    · have : {s : ℕ → Fin d | ∀ k : Fin n, s k = ι k} = ⋂ k : Fin n, (fun s => s k) ⁻¹' {ι k} := by
        ext s; simp
      rw [this]; exact MeasurableSet.iInter (fun k => measurable_pi_apply _ MeasurableSet.of_discrete)
    · have : {s : ℕ → ZMod 2 | ∀ k : Fin n, s k = β k} = ⋂ k : Fin n, (fun s => s k) ⁻¹' {β k} := by
        ext s; simp
      rw [this]; exact MeasurableSet.iInter (fun k => measurable_pi_apply _ MeasurableSet.of_discrete)
  have hset : M.pre n ⁻¹' {(x0, ι, β)} = M.X0 ⁻¹' {x0} ∩
      (fun ω => ((fun k => M.I k ω), (fun k => M.B k ω))) ⁻¹' C := by
    ext ω
    simp only [pre, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff,
      C, Set.mem_prod, Set.mem_ofPred_eq, funext_iff]
  rw [hset, M.ind0.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete hCm]
  have hIB : (fun ω => ((fun k => M.I k ω), (fun k => M.B k ω))) ⁻¹' C =
      (fun ω k => M.I k ω) ⁻¹' {s | ∀ k : Fin n, s k = ι k} ∩
        (fun ω k => M.B k ω) ⁻¹' {s | ∀ k : Fin n, s k = β k} := by
    ext ω; simp [C]
  have hmI : MeasurableSet {s : ℕ → Fin d | ∀ k : Fin n, s k = ι k} := by
    have : {s : ℕ → Fin d | ∀ k : Fin n, s k = ι k} = ⋂ k : Fin n, (fun s => s k) ⁻¹' {ι k} := by
      ext s; simp
    rw [this]; exact MeasurableSet.iInter (fun k => measurable_pi_apply _ MeasurableSet.of_discrete)
  have hmB : MeasurableSet {s : ℕ → ZMod 2 | ∀ k : Fin n, s k = β k} := by
    have : {s : ℕ → ZMod 2 | ∀ k : Fin n, s k = β k} = ⋂ k : Fin n, (fun s => s k) ⁻¹' {β k} := by
      ext s; simp
    rw [this]; exact MeasurableSet.iInter (fun k => measurable_pi_apply _ MeasurableSet.of_discrete)
  rw [hIB, M.indIB.measure_inter_preimage_eq_mul _ _ hmI hmB]
  change _ * (M.P {ω | ∀ k : Fin n, M.I k ω = ι k} * M.P {ω | ∀ k : Fin n, M.B k ω = β k}) = _
  rw [M.cyl_I, M.cyl_B, ← mul_pow, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    mul_comm ((d : ℝ≥0∞)⁻¹)]

/-- The next driver is independent of the past, with uniform law on `Fin d × {0,1}`. -/
theorem atom_succ (n : ℕ) (p : (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2))
    (e : Fin d × ZMod 2) :
    M.P (M.pre n ⁻¹' {p} ∩ {ω | (M.I n ω, M.B n ω) = e}) =
      M.P (M.pre n ⁻¹' {p}) * (2 * (d : ℝ≥0∞))⁻¹ := by
  have hset : M.pre n ⁻¹' {p} ∩ {ω | (M.I n ω, M.B n ω) = e} =
      M.pre (n + 1) ⁻¹' {(p.1, Fin.snoc p.2.1 e.1, Fin.snoc p.2.2 e.2)} := by
    ext ω
    simp only [pre, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.ext_iff, funext_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    tauto
  rw [hset, M.atom, M.atom, pow_succ, mul_assoc]

/-- Product formula: for every past event `S` and set `U` of driver values,
`P(past ∈ S, ε_{n+1} ∈ U) = P(past ∈ S) · #U/(2d)`. -/
theorem past_next (n : ℕ) (S : Set ((Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2)))
    (U : Finset (Fin d × ZMod 2)) :
    M.P (M.pre n ⁻¹' S ∩ {ω | (M.I n ω, M.B n ω) ∈ U}) =
      M.P (M.pre n ⁻¹' S) * ((U.card : ℝ≥0∞) * (2 * (d : ℝ≥0∞))⁻¹) := by
  classical
  let f : Ω → ((Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2)) × (Fin d × ZMod 2) :=
    fun ω => (M.pre n ω, (M.I n ω, M.B n ω))
  have hfm : Measurable f := (M.measurable_pre n).prodMk ((M.mI n).prodMk (M.mB n))
  have h1 : M.pre n ⁻¹' S ∩ {ω | (M.I n ω, M.B n ω) ∈ U} =
      f ⁻¹' ↑(S.toFinset ×ˢ U) := by
    ext ω; simp [f]
  have h2 : M.pre n ⁻¹' S = M.pre n ⁻¹' ↑S.toFinset := by simp
  rw [h1, ← sum_measure_preimage_singleton _ (fun _ _ => hfm MeasurableSet.of_discrete), h2,
    ← sum_measure_preimage_singleton _ (fun _ _ => M.measurable_pre n MeasurableSet.of_discrete),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have : ∀ e ∈ U, M.P (f ⁻¹' {(p, e)}) = M.P (M.pre n ⁻¹' {p}) * (2 * (d : ℝ≥0∞))⁻¹ := by
    intro e _
    rw [← M.atom_succ n p e]
    congr 1; ext ω; simp [f, Prod.ext_iff]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Question 3(a), first part (lines 279–280) and solution (lines 574–586):
`X` is a Markov chain for `ℱ` with the kernel `P` of the solution. -/
theorem filteredMarkov :
    Exam2526FilteredMarkov M.P M.filtration M.X (exam2526HcKernel d) := by
  classical
  refine ⟨fun n y => ?_, fun n A hA y z => ?_⟩
  · have : {ω | M.X n ω = y} = M.pre n ⁻¹' {p | G n p = y} := by
      ext ω; simp [X_eq_G]
    rw [this]; exact M.measurableSet_filtration_pre n _
  · obtain ⟨S, -, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
    have hA' : M.pre n ⁻¹' S ∩ {ω | M.X n ω = y} = M.pre n ⁻¹' (S ∩ {p | G n p = y}) := by
      ext ω; simp [X_eq_G]
    have hset : M.pre n ⁻¹' S ∩ {ω | M.X n ω = y} ∩ {ω | M.X (n + 1) ω = z} =
        M.pre n ⁻¹' (S ∩ {p | G n p = y}) ∩ {ω | (M.I n ω, M.B n ω) ∈
          Finset.univ.filter (fun e : Fin d × ZMod 2 => exam2526HcStep y e = z)} := by
      rw [← hA']
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, X]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rw [← h2]; exact h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rw [h2]; exact h3⟩
    rw [hset, M.past_next, hA']
    unfold exam2526HcKernel
    ring

/-- `{I_1,…,I_n} = {1,…,d}`. -/
def covered (n : ℕ) (ω : Ω) : Prop := ∀ i, ∃ k < n, M.I k ω = i

theorem covered_mono {n m : ℕ} (h : n ≤ m) {ω : Ω} (hc : M.covered n ω) : M.covered m ω :=
  fun i => by obtain ⟨k, hk, hi⟩ := hc i; exact ⟨k, by omega, hi⟩

open Classical in
/-- The coupon collector `T := inf{n ∈ ℕ : {I_1,…,I_n} = {1,…,d}}` (`inf ∅ = ∞`). -/
def T (ω : Ω) : WithTop ℕ := if h : ∃ n, M.covered n ω then (Nat.find h : WithTop ℕ) else ⊤

theorem T_le_iff (n : ℕ) (ω : Ω) : M.T ω ≤ n ↔ M.covered n ω := by
  classical
  unfold T
  constructor
  · intro hT
    split_ifs at hT with h
    · exact M.covered_mono (ENat.natCast_le_natCast.mp hT) (Nat.find_spec h)
    · exact absurd hT (by simp)
  · intro hc
    have h : ∃ n, M.covered n ω := ⟨n, hc⟩
    rw [dite_eq_left h]
    exact ENat.natCast_le_natCast.mpr (Nat.find_min' h hc)

theorem T_eq_iff (k : ℕ) (ω : Ω) :
    M.T ω = k ↔ M.covered k ω ∧ ∀ m < k, ¬ M.covered m ω := by
  classical
  unfold T
  constructor
  · intro hT
    split_ifs at hT with h
    · have hk : Nat.find h = k := ENat.natCast_inj.mp hT
      subst hk
      exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
    · exact absurd hT (by simp)
  · rintro ⟨hc, hmin⟩
    have h : ∃ n, M.covered n ω := ⟨k, hc⟩
    rw [dite_eq_left h]
    congr 1
    exact (Nat.find_eq_iff h).mpr ⟨hc, hmin⟩

theorem covered_eq_pre (n : ℕ) :
    {ω | M.covered n ω} = M.pre n ⁻¹' {p | ∀ i, ∃ t : Fin n, p.2.1 t = i} := by
  ext ω
  simp only [covered, Set.mem_ofPred_eq, Set.mem_preimage, pre]
  exact forall_congr' (fun i => ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨t, h⟩ => ⟨t, t.isLt, h⟩⟩)

/-- `T` is a stopping time for `ℱ_n = σ(X_0, I_1,…,I_n, B_1,…,B_n)`. -/
theorem isStoppingTime : IsStoppingTime M.filtration M.T := by
  intro n
  convert M.measurableSet_filtration_pre n {p | ∀ i, ∃ t : Fin n, p.2.1 t = i} using 1
  rw [← M.covered_eq_pre]
  ext ω; exact M.T_le_iff n ω

/-- `T < ∞` a.s. (coupon collector bound `P(T > m) ≤ d (1-1/d)^m`). -/
theorem T_finite (_hd : 1 ≤ d) : M.P {ω | M.T ω = ⊤} = 0 := by
  have := M.prob
  have hbound : ∀ m, M.P {ω | M.T ω = ⊤} ≤ (d : ℝ≥0∞) * (1 - (d : ℝ≥0∞)⁻¹) ^ m := by
    intro m
    have hsub : {ω | M.T ω = ⊤} ⊆ ⋃ i, exam2526CouponMiss M.I m i := by
      intro ω hω
      have hnc : ¬ M.covered m ω := by
        intro hc
        have := (M.T_le_iff m ω).mpr hc
        rw [Set.mem_ofPred_eq.mp hω] at this
        exact absurd this (by simp)
      simp only [covered, not_forall, not_exists, not_and] at hnc
      obtain ⟨i, hi⟩ := hnc
      simp only [Set.mem_iUnion, exam2526CouponMiss, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨i, fun k hk => hi k hk⟩
    calc M.P {ω | M.T ω = ⊤} ≤ M.P (⋃ i, exam2526CouponMiss M.I m i) := measure_mono hsub
      _ ≤ ∑ i, M.P (exam2526CouponMiss M.I m i) := measure_iUnion_fintype_le _ _
      _ = (d : ℝ≥0∞) * (1 - (d : ℝ≥0∞)⁻¹) ^ m := by
        simp_rw [(exam2526_coupon_miss_prob M.P M.I M.mI M.indI M.unifI m _).2]
        simp
  have hlt : 1 - (d : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d))
  have ht : Filter.Tendsto (fun m => (d : ℝ≥0∞) * (1 - (d : ℝ≥0∞)⁻¹) ^ m) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Or.inr (ENNReal.natCast_ne_top d) : (0 : ℝ≥0∞) ≠ 0 ∨ (d : ℝ≥0∞) ≠ ⊤)
    simpa using this
  exact le_antisymm (ge_of_tendsto' ht hbound) bot_le

/-- The `B`-shift of the drivers used for the symmetry argument. -/
def shiftEquiv (n : ℕ) (v : Fin d → ZMod 2) :
    (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2) ≃
      (Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2) where
  toFun p := (p.1, p.2.1, p.2.2 + v ∘ p.2.1)
  invFun p := (p.1, p.2.1, p.2.2 - v ∘ p.2.1)
  left_inv p := by simp
  right_inv p := by simp

theorem G_shift (v : Fin d → ZMod 2) (n : ℕ) (x0 : Fin d → ZMod 2) (ι : Fin n → Fin d)
    (β : Fin n → ZMod 2) :
    G n (x0, ι, β + v ∘ ι) = G n (x0, ι, β) + fun j => if ∃ t, ι t = j then v j else 0 := by
  induction n with
  | zero => funext j; simp [G]
  | succ n ih =>
    have h := ih (Fin.init ι) (Fin.init β)
    have hinit : Fin.init (β + v ∘ ι) = Fin.init β + v ∘ Fin.init ι := rfl
    simp only [G]
    rw [hinit, h]
    funext j
    simp only [exam2526HcStep, Pi.add_apply, Function.comp_apply]
    by_cases hj : j = ι (Fin.last n)
    · subst hj
      simp only [Function.update_self]
      rw [ite_eq_left ⟨Fin.last n, rfl⟩]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      simp only [Pi.add_apply]
      congr 1
      have : (∃ t, Fin.init ι t = j) ↔ ∃ t, ι t = j := by
        rw [Fin.exists_fin_succ' (P := fun t => ι t = j)]
        simp [Fin.init, Ne.symm hj, eq_comm]
      by_cases he : ∃ t, ι t = j
      · rw [ite_eq_left (this.mpr he), ite_eq_left he]
      · rw [ite_eq_right (fun h => he (this.mp h)), ite_eq_right he]

theorem slice_eq_pre (k : ℕ) (x : Fin d → ZMod 2) :
    {ω | M.T ω = k} ∩ {ω | M.X k ω = x} = M.pre k ⁻¹' {p | ((∀ i, ∃ t : Fin k, p.2.1 t = i) ∧
      ∀ m < k, ¬ ∀ i, ∃ t : Fin k, t.val < m ∧ p.2.1 t = i) ∧ G k p = x} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, T_eq_iff, X_eq_G]
  have hc : M.covered k ω ↔ ∀ i, ∃ t : Fin k, (M.pre k ω).2.1 t = i := by
    simp only [covered, pre]
    exact forall_congr' (fun i => ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨t, h⟩ => ⟨t, t.isLt, h⟩⟩)
  have hm : ∀ m < k, (M.covered m ω ↔ ∀ i, ∃ t : Fin k, t.val < m ∧ (M.pre k ω).2.1 t = i) := by
    intro m hmk
    simp only [covered, pre]
    exact forall_congr' (fun i => ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, by omega⟩, hj, h⟩,
      fun ⟨t, ht, h⟩ => ⟨t, ht, h⟩⟩)
  rw [hc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, fun m hmk hh => h2 m hmk ((hm m hmk).mpr hh)⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, fun m hmk hh => h2 m hmk ((hm m hmk).mp hh)⟩, h3⟩

theorem measure_pre_eq_sum (n : ℕ) (S : Set ((Fin d → ZMod 2) × (Fin n → Fin d) × (Fin n → ZMod 2))) :
    M.P (M.pre n ⁻¹' S) = ∑ p, S.indicator (fun p => M.P (M.pre n ⁻¹' {p})) p := by
  classical
  have h2 : M.pre n ⁻¹' S = M.pre n ⁻¹' ↑S.toFinset := by simp
  rw [h2, ← sum_measure_preimage_singleton _ (fun _ _ => M.measurable_pre n MeasurableSet.of_discrete),
    Finset.sum_indicator_eq_sum_filter (s := Finset.univ)]
  congr 1
  ext p; simp

/-- Symmetry: `P(T = k, X_k = x)` does not depend on `x`. -/
theorem slice_indep_of_state (k : ℕ) (x x' : Fin d → ZMod 2) :
    M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = x}) = M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = x'}) := by
  classical
  rw [M.slice_eq_pre, M.slice_eq_pre, M.measure_pre_eq_sum, M.measure_pre_eq_sum]
  refine (Equiv.sum_comp ((shiftEquiv (d := d)) k (x - x')) _).symm.trans ?_
  refine Finset.sum_congr rfl (fun p _ => ?_)
  obtain ⟨x0, ι, β⟩ := p
  have hatom : M.P (M.pre k ⁻¹' {(shiftEquiv (d := d)) k (x - x') (x0, ι, β)}) =
      M.P (M.pre k ⁻¹' {(x0, ι, β)}) := by
    rw [M.atom, M.atom]; rfl
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [hatom]
  have key : ∀ (c1 c2 : Prop) [Decidable c1] [Decidable c2] (a : ℝ≥0∞), (c1 ↔ c2) →
      (if c1 then a else 0) = (if c2 then a else 0) := by
    intro c1 c2 _ _ a h; by_cases hc : c2
    · rw [ite_eq_left hc, ite_eq_left (h.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (h.mp h'))]
  apply key
  change ((∀ i, ∃ t, ι t = i) ∧ ∀ m < k, ¬ ∀ i, ∃ t : Fin k, t.val < m ∧ ι t = i) ∧
      G k (x0, ι, β + (x - x') ∘ ι) = x ↔
    ((∀ i, ∃ t, ι t = i) ∧ ∀ m < k, ¬ ∀ i, ∃ t : Fin k, t.val < m ∧ ι t = i) ∧ G k (x0, ι, β) = x'
  by_cases hcov : ∀ i, ∃ t, ι t = i
  · have hmask : (fun j => if ∃ t, ι t = j then (x - x') j else 0) = x - x' := by
      funext j; rw [ite_eq_left (hcov j)]
    rw [G_shift, hmask]
    have : (G k (x0, ι, β) + (x - x') = x) ↔ G k (x0, ι, β) = x' := by
      constructor
      · intro h; rw [← sub_eq_iff_eq_add.mpr h.symm]; abel
      · intro h; rw [h]; abel
    rw [this]
  · simp [hcov]

/-- `P(T = k, X_k = x) = P(T = k) 2^{-d}`. -/
theorem slice_uniform (k : ℕ) (x : Fin d → ZMod 2) :
    M.P ({ω | M.T ω = k} ∩ {ω | M.X k ω = x}) = M.P {ω | M.T ω = k} * ((2 : ℝ≥0∞) ^ d)⁻¹ := by
  have hTk : MeasurableSet {ω | M.T ω = k} := M.filtration.le k _ (M.isStoppingTime.measurableSet_eq k)
  have hsum := exam2526_measure_eq_tsum M.filteredMarkov k _ hTk
  simp_rw [M.slice_indep_of_state k _ x] at hsum
  rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card] at hsum
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENat.toENNReal_coe] at hsum
  rw [hsum]
  push_cast
  rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- Question 3(b) (lines 281–283) and solution (lines 593–599): the coupon collector
`T = inf{n : {I_1,…,I_n} = {1,…,d}}` is a TFS for `ℱ`, with `X_T` uniform on `E`. -/
theorem source_exam2526_hc_tfs (hd : 1 ≤ d) :
    Exam2526StrongStationaryTime M.P M.filtration M.X (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) M.T := by
  have := M.prob
  exact exam2526_tfs_of_slices M.P M.filtration M.X _ M.T M.isStoppingTime
    (fun n y => M.filteredMarkov.measurableSet_eq n y) (M.T_finite hd) (fun k y => M.slice_uniform k y)

/-- Question 3(a) (lines 279–280) with its solution (lines 574–592): `X` is a Markov chain
(for `ℱ`) with the kernel `P(x,y) = 1/(2d)` if `|x-y| = 1`, `1/2` if `x = y`, `0`
otherwise; it is irreducible and aperiodic (positive diagonal), and the uniform law is
reversible, hence invariant. -/
theorem source_exam2526_hc_markov (hd : 1 ≤ d) :
    Exam2526FilteredMarkov M.P M.filtration M.X (exam2526HcKernel d) ∧
      (∀ x y, exam2526HcKernel d x y =
        if hammingDist x y = 1 then (2 * (d : ℝ≥0∞))⁻¹ else if x = y then 2⁻¹ else 0) ∧
      SourceCycleIrreducible (exam2526HcKernel d) ∧
      (∀ x, 0 < exam2526HcKernel d x x ∧
        sourceKernelPeriod (fun a b => (exam2526HcKernel d a b).toReal) x = 1) ∧
      SourceDetailedBalance (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) (exam2526HcKernel d) ∧
      InvariantENNWeight (exam2526HcKernel d) (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) := by
  obtain ⟨h1, h2, _⟩ := exam2526_hc_uniform_reversible_invariant hd
  exact ⟨M.filteredMarkov, exam2526_hc_kernel_formula hd, exam2526_hc_irreducible hd,
    exam2526_hc_aperiodic hd, h1, h2⟩

end Exam2526HypercubeModel

end ProSto.Markov
