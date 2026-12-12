import ProSto.Markov.FosterPositiveHitFirstStep
import ProSto.Markov.SingletonExcursionRewardExpectation
import ProSto.Markov.InvariantProbabilityPositiveRecurrence
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies

/-! Probabilistic (Kakutani-type) representation of the solution of the
Poisson problem `L g = f`, `L = P - I`, on a finite irreducible chain with
`μ f = 0`, `ch-markov.tex` lines 3629–3630:
`g(x) = - E^x[ f(X₀) + ⋯ + f(X_{T⁺_z - 1}) ]`, `T⁺_z` the first return/entrance
time to a fixed state `z` at a positive time. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Nonnegative reward accumulated strictly before the first entrance time
`T_z = inf {n ≥ 0 : ω n = z}` (time zero included). -/
def entranceReward (z : E) (φ : E → ℝ) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑' n : ℕ, if (∀ j ≤ n, ω j ≠ z) then ENNReal.ofReal (φ (ω n)) else 0

/-- The real reward `f(ω 0) + ⋯ + f(ω (T⁺_z - 1))` over the first excursion
from time `0` to the first positive-time visit `T⁺_z` of `z`; `0` if there is
no such visit (a null event in the theorem below). -/
def poissonExcursionReward (z : E) (f : E → ℝ) (ω : ℕ → E) : ℝ :=
  match actualFirstReturn z ω with
  | some t => pathRewardSum f t ω
  | none => 0

theorem beforeReturn_succ_iff (z : E) (ω : ℕ → E) (n : ℕ) :
    beforeReturnTime (actualFirstReturn z) (n+1) ω ↔ ∀ j ≤ n, ω (j+1) ≠ z := by
  unfold beforeReturnTime
  cases ht : actualFirstReturn z ω with
  | none =>
    simp only [true_iff]
    intro j _ hj
    have hn : ¬ ∃ t, actualFirstReturn z ω = some t := by simp [ht]
    exact hn ((actualFirstReturn_isSome_iff z ω).mpr ⟨j+1, by omega, hj⟩)
  | some t =>
    have hs := (actualFirstPositiveSetHit_eq_some_iff {z} ω t).mp
      (by rw [actualFirstPositiveSetHit_singleton]; exact ht)
    simp only
    constructor
    · intro hn j hj hz
      exact hs.2.2 (j+1) (by omega) (by omega) hz
    · intro h
      by_contra hc
      exact h (t-1) (by omega) (by rw [Nat.sub_add_cancel hs.1]; exact hs.2.1)

theorem beforeReturn_zero (z : E) (ω : ℕ → E) :
    beforeReturnTime (actualFirstReturn z) 0 ω := by
  unfold beforeReturnTime
  cases ht : actualFirstReturn z ω with
  | none => trivial
  | some t =>
    exact ((actualFirstPositiveSetHit_eq_some_iff {z} ω t).mp
      (by rw [actualFirstPositiveSetHit_singleton]; exact ht)).1

/-- First-step path identity: excursion reward = present reward + entrance
reward of the shifted path. -/
theorem excursionReward_eq_shift (z : E) (φ : E → ℝ) (ω : ℕ → E) :
    nonnegativeFirstExcursionReward z φ ω =
      ENNReal.ofReal (φ (ω 0)) + entranceReward z φ (fun i => ω (i+1)) := by
  unfold nonnegativeFirstExcursionReward entranceReward
  rw [tsum_eq_zero_add' CompleteLattice.summable, ite_eq_left (beforeReturn_zero z ω)]
  congr 1
  apply tsum_congr
  intro n
  by_cases hb : beforeReturnTime (actualFirstReturn z) (n+1) ω
  · rw [ite_eq_left hb, ite_eq_left ((beforeReturn_succ_iff z ω n).mp hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb ((beforeReturn_succ_iff z ω n).mpr h))]

theorem entranceReward_eq_of_ne (z : E) (φ : E → ℝ) (ω : ℕ → E) (h0 : ω 0 ≠ z) :
    entranceReward z φ ω = nonnegativeFirstExcursionReward z φ ω := by
  unfold nonnegativeFirstExcursionReward entranceReward
  apply tsum_congr
  intro n
  have hiff : (∀ j ≤ n, ω j ≠ z) ↔ beforeReturnTime (actualFirstReturn z) n ω := by
    cases n with
    | zero =>
      simp only [nonpos_iff_eq_zero, forall_eq, beforeReturn_zero z ω, iff_true]
      exact h0
    | succ m =>
      rw [beforeReturn_succ_iff]
      constructor
      · intro h j hj; exact h (j+1) (by omega)
      · intro h j hj
        rcases j with _ | j
        · exact h0
        · exact h j (by omega)
  by_cases hb : beforeReturnTime (actualFirstReturn z) n ω
  · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.mp h))]

theorem entranceReward_eq_zero (z : E) (φ : E → ℝ) (ω : ℕ → E) (h0 : ω 0 = z) :
    entranceReward z φ ω = 0 :=
  tsum_eq_zero_iff.mpr fun _ => ite_eq_right (fun h => h 0 (Nat.zero_le _) h0)

theorem measurable_entranceReward (z : E) (φ : E → ℝ) : Measurable (entranceReward z φ) := by
  apply Measurable.tsum
  intro n
  refine Measurable.ite ?_ ((ENNReal.measurable_ofReal.comp (measurable_of_countable φ)).comp
    (measurable_pi_apply n)) measurable_const
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  change MeasurableSet ((fun ω : ℕ → E => ω j) ⁻¹' ({z}ᶜ : Set E))
  exact (measurableSet_singleton z).compl.preimage (measurable_pi_apply j)

omit [DecidableEq E] in
theorem measurable_excursionReward (z : E) (φ : E → ℝ) :
    Measurable (nonnegativeFirstExcursionReward z φ) := by
  apply Measurable.tsum
  intro n
  exact Measurable.ite (measurableSet_before_actualFirstReturn z n)
    ((ENNReal.measurable_ofReal.comp (measurable_of_countable φ)).comp (measurable_pi_apply n))
    measurable_const

theorem canonicalSourceLawFrom_ae_initial (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ω 0 = x := by
  let := (canonicalSourceLawFrom K hK x).probability
  have h := canonicalSourceLawFrom_marginal K hK x 0 x
  simp only [countableKernelPower, ite_true] at h
  exact (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr h

/-- Lebesgue first-step identity for the excursion reward. -/
theorem excursionReward_firstStep (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (z : E) (φ : E → ℝ) (x : E) :
    (∫⁻ ω, nonnegativeFirstExcursionReward z φ ω ∂(canonicalSourceLawFrom K hK x).measure) =
      ENNReal.ofReal (φ x) + ∑' y, K x y *
        (if y = z then 0 else
          ∫⁻ ω, nonnegativeFirstExcursionReward z φ ω ∂(canonicalSourceLawFrom K hK y).measure) := by
  let := (canonicalSourceLawFrom K hK x).probability
  have hs := canonical_lintegral_shift_one_eq_tsum K hK x (entranceReward z φ)
    (measurable_entranceReward z φ)
  have hshift : Measurable (fun ω : ℕ → E => entranceReward z φ (fun i => ω (i+1))) :=
    (measurable_entranceReward z φ).comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply (i+1)))
  calc (∫⁻ ω, nonnegativeFirstExcursionReward z φ ω ∂(canonicalSourceLawFrom K hK x).measure)
      = ∫⁻ ω, ENNReal.ofReal (φ x) + entranceReward z φ (fun i => ω (i+1))
          ∂(canonicalSourceLawFrom K hK x).measure := by
        apply lintegral_congr_ae
        filter_upwards [canonicalSourceLawFrom_ae_initial K hK x] with ω hω
        rw [excursionReward_eq_shift, hω]
    _ = ENNReal.ofReal (φ x) + ∑' y, K x y *
          ∫⁻ ω, entranceReward z φ ω ∂(canonicalSourceLawFrom K hK y).measure := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hs]
    _ = _ := by
        congr 1
        apply tsum_congr
        intro y
        congr 1
        split_ifs with hy
        · rw [lintegral_congr_ae (g := fun _ => 0)]
          · simp
          · filter_upwards [canonicalSourceLawFrom_ae_initial K hK y] with ω hω
            exact entranceReward_eq_zero z φ ω (hω.trans hy)
        · apply lintegral_congr_ae
          filter_upwards [canonicalSourceLawFrom_ae_initial K hK y] with ω hω
          exact entranceReward_eq_of_ne z φ ω (hω ▸ hy)

/-- Finiteness propagates along the first-step system from `z` by irreducibility. -/
theorem finite_of_firstStep_system (K : E → E → ℝ≥0∞)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) (z : E)
    (A a : E → ℝ≥0∞) (heq : ∀ x, A x = a x + ∑' y, K x y * (if y = z then 0 else A y))
    (hz : A z < ⊤) : ∀ x, A x < ⊤ := by
  let B : E → ℝ≥0∞ := fun y => if y = z then 0 else A y
  have hA : ∀ w, B w < ⊤ → A w < ⊤ := by
    intro w hw
    by_cases h : w = z
    · exact h ▸ hz
    · simpa [B, h] using hw
  have key : ∀ n x, 0 < countableKernelPower K n z x → B x < ⊤ := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases h : z = x
      · simp [B, ← h]
      · simp [countableKernelPower, h] at hx
    | succ n ih =>
      intro x hx
      simp only [countableKernelPower, countableKernelComp] at hx
      obtain ⟨w, hw⟩ : ∃ w, 0 < countableKernelPower K n z w * K w x := by
        by_contra! hc
        exact (ne_of_gt hx) (tsum_eq_zero_iff.mpr fun w => le_antisymm (hc w) bot_le)
      have hpw := (CanonicallyOrderedAdd.mul_pos.mp hw)
      have hAw := hA w (ih w hpw.1)
      have hle : K w x * B x ≤ A w := by
        rw [heq w]
        exact le_add_left (le_tsum (f := fun y => K w y * B y) x)
      have hlt : K w x * B x < ⊤ := lt_of_le_of_lt hle hAw
      rcases ENNReal.mul_lt_top_iff.mp hlt with h | h | h
      · exact h.2
      · exact absurd h (ne_of_gt hpw.2)
      · rw [h]; exact ENNReal.zero_lt_top
  intro x
  by_cases h : x = z
  · exact h ▸ hz
  · obtain ⟨n, -, hn⟩ := hirr z x
    exact hA x (key n x hn)

variable [Fintype E]

/-- **Poisson problem, Kakutani representation.** `P` irreducible on the
finite set `E`, `μ` its invariant law, `f : E → ℝ` of `μ`-mean zero, `z ∈ E`
any reference state. The first-excursion reward
`R = f(X₀)+⋯+f(X_{T⁺_z-1})` is integrable under every `ℙ^x`, `T⁺_z < ∞`
`ℙ^x`-a.s., and `g(x) = - E^x(R)` solves the Poisson equation
`(L g)(x) = ∑_y P(x,y) g(y) - g(x) = f(x)` for every `x`, normalized by
`g(z) = 0` (a variant of the Dirichlet problem with boundary `{z}`). -/
theorem source_poisson_kakutani_representation (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight K (fun y => μ {y}))
    (f : E → ℝ) (hf : ∫ y, f y ∂μ = 0) (z : E) :
    let g : E → ℝ := fun x =>
      -∫ ω, poissonExcursionReward z f ω ∂(canonicalSourceLawFrom K hK x).measure
    (∀ x, ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ∃ n, 0 < n ∧ ω n = z) ∧
    (∀ x, Integrable (poissonExcursionReward z f) (canonicalSourceLawFrom K hK x).measure) ∧
    g z = 0 ∧
    ∀ x, (∑ y, (K x y).toReal * g y) - g x = f x := by
  intro g
  let P : E → Measure (ℕ → E) := fun x => (canonicalSourceLawFrom K hK x).measure
  have hP (x : E) : IsProbabilityMeasure (P x) := (canonicalSourceLawFrom K hK x).probability
  let A : (E → ℝ) → E → ℝ≥0∞ := fun φ x => ∫⁻ ω, nonnegativeFirstExcursionReward z φ ω ∂P x
  have hstep (φ : E → ℝ) (x : E) :
      A φ x = ENNReal.ofReal (φ x) + ∑' y, K x y * (if y = z then 0 else A φ y) :=
    excursionReward_firstStep K hK z φ x
  -- invariant weights and the cycle formula at `z`
  have hfin : ∀ y, μ {y} ≠ ⊤ := fun y => measure_ne_top μ _
  have hsum := probabilityMeasure_atom_sum μ inferInstance
  have hnz : ∃ y, 0 < μ {y} := by
    by_contra! h
    have : (∑' y, μ {y}) = 0 := tsum_eq_zero_iff.mpr fun y => le_antisymm (h y) bot_le
    rw [hsum] at this; exact one_ne_zero this
  have hpos (y : E) : 0 < μ {y} := invariantENNWeight_pos_of_irreducible K _ hμ hnz hirr y
  have hrec := (irreducible_invariantProbability_positiveRecurrent K hK _ hμ hsum hirr).1
  have hw (y : E) : canonicalReturnOccupationWeight K hK z y = μ {y} / μ {z} :=
    (invariant_ratio_eq_canonicalReturnOccupation_of_recurrent K hK _ hμ hfin hnz hirr z (hrec z) y).symm
  have hcycle (φ : E → ℝ) : A φ z = ∑ y, ENNReal.ofReal (φ y) * (μ {y} / μ {z}) := by
    change (∫⁻ ω, nonnegativeFirstExcursionReward z φ ω ∂(canonicalSourceLawFrom K hK z).measure) = _
    rw [nonnegativeFirstExcursionReward_lintegral, returnOccupationMeasure, lintegral_sum_measure,
      tsum_fintype]
    apply Finset.sum_congr rfl
    intro y _
    rw [lintegral_smul_measure, lintegral_dirac, hw, smul_eq_mul, mul_comm]
  have hzfin (φ : E → ℝ) : A φ z < ⊤ := by
    rw [hcycle]
    exact ENNReal.sum_lt_top.mpr fun y _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top (hfin y) (ne_of_gt (hpos z)))
  have hAfin (φ : E → ℝ) (x : E) : A φ x < ⊤ :=
    finite_of_firstStep_system K hirr z (A φ) (fun x => ENNReal.ofReal (φ x)) (hstep φ) (hzfin φ) x
  -- almost sure return, from the finite mean of the reward `1`
  have hret (x : E) : ∀ᵐ ω ∂P x, ∃ t, actualFirstReturn z ω = some t := by
    filter_upwards [ae_lt_top (measurable_excursionReward z (fun _ => (1:ℝ))) (hAfin _ x).ne]
      with ω hω
    by_contra hn
    have hnone : actualFirstReturn z ω = none := by
      cases h : actualFirstReturn z ω with
      | none => rfl
      | some t => exact absurd ⟨t, h⟩ hn
    have htop : nonnegativeFirstExcursionReward z (fun _ => (1:ℝ)) ω = ⊤ := by
      unfold nonnegativeFirstExcursionReward
      simp only [beforeReturnTime, hnone, ite_true, ENNReal.ofReal_one]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    exact absurd hω (by rw [htop]; exact lt_irrefl _)
  refine ⟨fun x => ?_, ?_⟩
  · filter_upwards [hret x] with ω ⟨t, ht⟩
    exact (actualFirstReturn_isSome_iff z ω).mp ⟨t, ht⟩
  -- positive and negative parts
  let fp : E → ℝ := fun y => max (f y) 0
  let fm : E → ℝ := fun y => max (-f y) 0
  have hfp : ∀ y, 0 ≤ fp y := fun y => le_max_right _ _
  have hfm : ∀ y, 0 ≤ fm y := fun y => le_max_right _ _
  have hfpm : ∀ y, fp y - fm y = f y := fun y => by
    simp only [fp, fm]; rcases le_total (f y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  let Hp := nonnegativeFirstExcursionReward z fp
  let Hm := nonnegativeFirstExcursionReward z fm
  have hrep (x : E) : poissonExcursionReward z f =ᵐ[P x] fun ω => (Hp ω).toReal - (Hm ω).toReal := by
    filter_upwards [hret x] with ω ⟨t, ht⟩
    simp only [Hp, Hm, poissonExcursionReward, ht,
      nonnegativeFirstExcursionReward_of_hit z fp hfp ω t ht,
      nonnegativeFirstExcursionReward_of_hit z fm hfm ω t ht]
    unfold pathRewardSum
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hfp _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hfm _), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (hfpm _).symm
  have hintp (x : E) : Integrable (fun ω => (Hp ω).toReal) (P x) :=
    integrable_toReal_of_lintegral_ne_top (measurable_excursionReward z fp).aemeasurable (hAfin fp x).ne
  have hintm (x : E) : Integrable (fun ω => (Hm ω).toReal) (P x) :=
    integrable_toReal_of_lintegral_ne_top (measurable_excursionReward z fm).aemeasurable (hAfin fm x).ne
  have hint (x : E) : Integrable (poissonExcursionReward z f) (P x) :=
    ((hintp x).sub (hintm x)).congr (hrep x).symm
  have hval (x : E) : (∫ ω, poissonExcursionReward z f ω ∂P x) = (A fp x).toReal - (A fm x).toReal := by
    rw [integral_congr_ae (hrep x), integral_sub (hintp x) (hintm x),
      integral_toReal (measurable_excursionReward z fp).aemeasurable
        (ae_lt_top (measurable_excursionReward z fp) (hAfin fp x).ne),
      integral_toReal (measurable_excursionReward z fm).aemeasurable
        (ae_lt_top (measurable_excursionReward z fm) (hAfin fm x).ne)]
  refine ⟨hint, ?_⟩
  -- normalization `g z = 0` by the cycle formula and `μ f = 0`
  have hreal (φ : E → ℝ) (hφ : ∀ y, 0 ≤ φ y) :
      (A φ z).toReal = ∑ y, φ y * (μ.real {y} / μ.real {z}) := by
    rw [hcycle, ENNReal.toReal_sum (fun y _ => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top (hfin y) (ne_of_gt (hpos z)))).ne)]
    apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ y), ENNReal.toReal_div]
    rfl
  have hz0 : (∫ ω, poissonExcursionReward z f ω ∂P z) = 0 := by
    rw [hval, hreal fp hfp, hreal fm hfm, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, hfpm, mul_div_assoc', ← Finset.sum_div]
    rw [integral_fintype (Integrable.of_finite (μ := μ) (f := f))] at hf
    simp only [smul_eq_mul] at hf
    rw [show (∑ y, f y * μ.real {y}) = ∑ y, μ.real {y} * f y from
      Finset.sum_congr rfl fun y _ => mul_comm _ _, hf, zero_div]
  have hgz : g z = 0 := by simp only [g]; change -(∫ ω, poissonExcursionReward z f ω ∂P z) = 0; rw [hz0, neg_zero]
  refine ⟨hgz, fun x => ?_⟩
  -- the generator equation from the first-step systems
  have hB (φ : E → ℝ) (y : E) : (if y = z then 0 else A φ y) < ⊤ := by
    split_ifs
    · exact ENNReal.zero_lt_top
    · exact hAfin φ y
  have hrow (φ : E → ℝ) (hφ : ∀ y, 0 ≤ φ y) :
      (A φ x).toReal = φ x + ∑ y, (K x y).toReal * (if y = z then 0 else A φ y).toReal := by
    have hKfin (y : E) : K x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← hK x]; exact ENNReal.le_tsum y)
    rw [hstep φ x, tsum_fintype, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun y _ => ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hKfin y)) (hB φ y)).ne,
      ENNReal.toReal_ofReal (hφ x), ENNReal.toReal_sum
        (fun y _ => (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hKfin y)) (hB φ y)).ne)]
    simp only [ENNReal.toReal_mul]
  have hBdiff (y : E) : (if y = z then 0 else A fp y).toReal - (if y = z then 0 else A fm y).toReal =
      ∫ ω, poissonExcursionReward z f ω ∂P y := by
    split_ifs with hy
    · rw [hy, hz0]; simp
    · rw [hval]
  have hgx : g x = -((A fp x).toReal - (A fm x).toReal) := by
    simp only [g]; change -(∫ ω, poissonExcursionReward z f ω ∂P x) = _; rw [hval]
  have hgy (y : E) : g y = -((if y = z then 0 else A fp y).toReal -
      (if y = z then 0 else A fm y).toReal) := by
    rw [hBdiff]
  rw [hgx, hrow fp hfp, hrow fm hfm]
  simp_rw [hgy]
  rw [← hfpm x]
  simp only [mul_neg, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

end ProSto.Markov
