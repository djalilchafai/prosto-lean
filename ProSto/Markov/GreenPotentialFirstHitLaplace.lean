import ProSto.Markov.GreenPotentialFirstHit
import Mathlib.Probability.Process.Stopping

/-!
# Laplace transform of the first-hit time from the strong-Markov decomposition

Source: `ch-markov.tex`, theorem `MarkovGH` (iii), proof lines 784–794. The
proof rewrites the discounted positive-time occupation as the occupation after
`T*_y`, factors out `exp(-lam T*_y)` by the strong Markov property, and applies
Tonelli to identify the two Green series.

The path law and its one-time marginals, the first-hit contract, and the
weighted strong-Markov property at `T*_y` are explicit inputs. In particular,
this module does not construct a chain law or prove the stopping-time strong
Markov theorem from a process API.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- Discount factor `exp(-lam n)` as an extended nonnegative real. -/
def laplaceWeight (lam : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * (n : ℝ)))

theorem laplaceWeight_add (lam : ℝ) (m n : ℕ) :
    laplaceWeight lam (m + n) = laplaceWeight lam m * laplaceWeight lam n := by
  unfold laplaceWeight
  rw [show -lam * ((m + n : ℕ) : ℝ) = (-lam * (m : ℝ)) + (-lam * (n : ℝ)) by push_cast; ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- Laplace-weighted Green potential including time zero. -/
def pathLaplaceGreenPotential {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (lam : ℝ) (y : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ,
    laplaceWeight lam n * if ω n = y then (1 : ℝ≥0∞) else 0 ∂P

/-- Laplace-weighted positive-time potential `G*ₗ(x,y)`. -/
def pathLaplaceGreenPotentialStar {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (lam : ℝ) (y : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ,
    laplaceWeight lam (n + 1) * if ω (n + 1) = y then (1 : ℝ≥0∞) else 0 ∂P

/-- Kernel definition of the Laplace-weighted Green potential. -/
noncomputable def kernelLaplaceGreenPotential {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (lam : ℝ) (x y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, laplaceWeight lam n * countableKernelPower K n x y

/-- Kernel definition of the Laplace-weighted positive-time potential. -/
noncomputable def kernelLaplaceGreenPotentialStar {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (lam : ℝ) (x y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, laplaceWeight lam (n + 1) * countableKernelPower K (n + 1) x y

/-- The pointwise discount attached to a finite first hit, written as a
countable sum over the fibers of the first-hit time. -/
def firstHitLaplaceWeight {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (lam : ℝ) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑' t : ℕ, if T ω = some t then laplaceWeight lam t else 0

/-- Discounted probability of a finite first hit, `Eˣ[exp(-lamT*_y);T*_y<∞]`,
defined as the integral of the measurable first-hit discount. -/
def firstHitLaplaceTransform {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (T : (ℕ → E) → Option ℕ) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, firstHitLaplaceWeight T lam ω ∂P

theorem firstHitFiber_eq_conditions {E : Type*} [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (t : ℕ) :
    {ω | T y ω = some t} =
      {ω | ω t = y ∧ 0 < t ∧ ∀ k, 0 < k → k < t → ω k ≠ y} := by
  ext ω
  constructor
  · intro hT
    change T y ω = some t at hT
    have h := hFirst y ω
    simp only [IsFirstHitTime, hT] at h
    rcases h with ⟨ht, hHit, hBefore⟩
    exact ⟨hHit, ht, hBefore⟩
  · rintro ⟨hHit, ht, hBefore⟩
    cases hT : T y ω with
    | none =>
        have h := hFirst y ω
        simp only [IsFirstHitTime, hT] at h
        exact (h t ht hHit).elim
    | some s =>
        have h := hFirst y ω
        simp only [IsFirstHitTime, hT] at h
        rcases h with ⟨hs, hAtS, hNoEarlier⟩
        have hst : s = t := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hst | hts
          · exact hBefore s hs hst hAtS
          · exact hNoEarlier t ht hts hHit
        simpa [hst] using hT

theorem measurable_firstHitFiber {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (t : ℕ) : MeasurableSet {ω | T y ω = some t} := by
  classical
  rw [firstHitFiber_eq_conditions T hFirst y t]
  let S := Finset.Ico 1 t
  have hBeforeSet : {ω : ℕ → E | ∀ k, 0 < k → k < t → ω k ≠ y} =
      ⋂ k ∈ S, {ω : ℕ → E | ω k ≠ y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkt⟩
      exact h k (by omega) hkt
    · intro h k hk1 hkt
      exact h k (Finset.mem_Ico.mpr ⟨by omega, hkt⟩)
  have hBeforeMeas : MeasurableSet {ω : ℕ → E | ∀ k, 0 < k → k < t → ω k ≠ y} := by
    rw [hBeforeSet]
    apply Finset.measurableSet_biInter
    intro k hk
    exact (measurableSet_singleton y).compl.preimage
      (measurable_pi_apply k : Measurable (fun ω : ℕ → E => ω k))
  by_cases ht : 0 < t
  · have hHit : MeasurableSet {ω : ℕ → E | ω t = y} :=
      (measurableSet_singleton y).preimage
        (measurable_pi_apply t : Measurable (fun ω : ℕ → E => ω t))
    simp [ht, Set.ofPred_and, hHit.inter hBeforeMeas]
  · simp [ht]

theorem measurableSet_piLE_coordinate {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (k n : ℕ) (hkn : k ≤ n) (y : E) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => E) n]
      {ω : ℕ → E | ω k = y} := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  rw [MeasurableSpace.measurableSet_comap]
  let hk : k ∈ Finset.Iic n := Finset.mem_Iic.mpr hkn
  refine ⟨{u | u ⟨k, hk⟩ = y}, ?_, ?_⟩
  · exact (measurableSet_singleton y).preimage
      (measurable_pi_apply (⟨k, hk⟩ : {i : ℕ // i ∈ Finset.Iic n}) :
        Measurable (fun u : {i : ℕ // i ∈ Finset.Iic n} → E => u ⟨k, hk⟩))
  · ext ω
    simp [Preorder.frestrictLe]

theorem measurable_firstHitFiber_piLE {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (t n : ℕ) (htn : t ≤ n) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => E) n]
      {ω | T y ω = some t} := by
  classical
  rw [firstHitFiber_eq_conditions T hFirst y t]
  let S := Finset.Ico 1 t
  have hBeforeSet : {ω : ℕ → E | ∀ k, 0 < k → k < t → ω k ≠ y} =
      ⋂ k ∈ S, {ω : ℕ → E | ω k ≠ y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkt⟩
      exact h k (by omega) hkt
    · intro h k hk1 hkt
      exact h k (Finset.mem_Ico.mpr ⟨by omega, hkt⟩)
  have hBeforeMeas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => E) n]
      {ω : ℕ → E | ∀ k, 0 < k → k < t → ω k ≠ y} := by
    rw [hBeforeSet]
    apply Finset.measurableSet_biInter
    intro k hk
    apply MeasurableSet.compl
    apply measurableSet_piLE_coordinate k n (by
      rcases Finset.mem_Ico.mp hk with ⟨_, hkt⟩
      omega) y
  have hHit : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => E) n]
      {ω : ℕ → E | ω t = y} := measurableSet_piLE_coordinate t n htn y
  by_cases ht : 0 < t
  · simp [ht, Set.ofPred_and, hHit.inter hBeforeMeas]
  · simp [ht]

/-- The option-valued first hit viewed as a possibly infinite stopping time. -/
def firstHitTimeWithTop {E : Type*} (T : E → (ℕ → E) → Option ℕ) (y : E)
    (ω : ℕ → E) : WithTop ℕ :=
  match T y ω with
  | none => ⊤
  | some t => t

/-- A pathwise first hit is a stopping time for the natural coordinate
filtration: the event that it has occurred by `n` is the finite union of its
measurable fibers with indices at most `n`. -/
theorem isStoppingTime_firstHitTimeWithTop {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T) (y : E) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => E))
      (firstHitTimeWithTop T y) := by
  intro n
  have hSet : {ω : ℕ → E | firstHitTimeWithTop T y ω ≤ n} =
      ⋃ t ∈ Finset.range (n + 1), {ω | T y ω = some t} := by
    ext ω
    cases hT : T y ω <;> simp [firstHitTimeWithTop, hT]
  have hUnion : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => E) n]
      (⋃ t ∈ Finset.range (n + 1), {ω | T y ω = some t}) := by
    apply Finset.measurableSet_biUnion
    intro t ht
    exact measurable_firstHitFiber_piLE T hFirst y t n
      (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  exact hSet.symm ▸ hUnion

theorem firstHitLaplaceWeight_eq_match {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (lam : ℝ) (ω : ℕ → E) :
    firstHitLaplaceWeight T lam ω =
      match T ω with
      | none => 0
      | some t => laplaceWeight lam t := by
  classical
  cases hT : T ω with
  | none =>
      simp [firstHitLaplaceWeight, hT]
  | some t =>
    let f : ℕ → ℝ≥0∞ := fun n =>
      if T ω = some n then laplaceWeight lam n else 0
    have hsum : (∑' n : ℕ, f n) = f t := tsum_eq_single t (by
      intro n hn
      have hneq : T ω ≠ some n := by
        rw [hT]
        intro he
        injection he with heq
        exact hn heq.symm
      simp [f, hneq])
    simp [firstHitLaplaceWeight, f, hT] at hsum ⊢

theorem firstHitLaplaceWeight_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (lam : ℝ) : Measurable (firstHitLaplaceWeight (T y) lam) := by
  classical
  unfold firstHitLaplaceWeight
  apply Measurable.tsum
  intro t
  exact measurable_const.ite (measurable_firstHitFiber T hFirst y t)
    measurable_const

/-- Every coordinate of the path shifted to its first hit is measurable:
split over the measurable fibers `T_y=t`, and use the original coordinate
on the no-hit fiber. -/
theorem measurable_pathShiftAtFirstHit {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (n : ℕ) :
    Measurable (fun ω : ℕ → E => pathShiftAtFirstHit (T y) ω n) := by
  classical
  have hNoneEq : {ω : ℕ → E | T y ω = none} =
      (⋃ t : ℕ, {ω | T y ω = some t})ᶜ := by
    ext ω
    cases hT : T y ω <;> simp [hT]
  have hNone : MeasurableSet {ω : ℕ → E | T y ω = none} := by
    rw [hNoneEq]
    exact (MeasurableSet.iUnion fun t => measurable_firstHitFiber T hFirst y t).compl
  have hCoord (z : E) : MeasurableSet
      {ω : ℕ → E | pathShiftAtFirstHit (T y) ω n = z} := by
    have hSet : {ω : ℕ → E | pathShiftAtFirstHit (T y) ω n = z} =
        ({ω | T y ω = none} ∩ {ω | ω n = z}) ∪
          ⋃ t : ℕ, ({ω | T y ω = some t} ∩ {ω | ω (t + n) = z}) := by
      ext ω
      cases hT : T y ω <;> simp [pathShiftAtFirstHit, hT]
    rw [hSet]
    apply (hNone.inter ((measurableSet_singleton z).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))).union
    apply MeasurableSet.iUnion
    intro t
    exact (measurable_firstHitFiber T hFirst y t).inter
      ((measurableSet_singleton z).preimage
        (measurable_pi_apply (t + n) : Measurable (fun ω : ℕ → E => ω (t + n))))
  intro s hs
  have hPre : (fun ω : ℕ → E => pathShiftAtFirstHit (T y) ω n) ⁻¹' s =
      ⋃ z ∈ s, {ω | pathShiftAtFirstHit (T y) ω n = z} := by
    ext ω
    simp
  rw [hPre]
  apply MeasurableSet.iUnion
  intro z
  apply MeasurableSet.iUnion
  intro hz
  exact hCoord z

theorem measurable_pathShiftAtFirstHit_path {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) : Measurable (pathShiftAtFirstHit (T y)) := by
  apply measurable_pi_iff.mpr
  intro n
  exact measurable_pathShiftAtFirstHit T hFirst y n

/-- The original match-valued transform is exactly the integral of the
measurable countable-fiber weight. -/
theorem firstHitLaplaceTransform_eq_lintegral_weight
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ)
    (lam : ℝ) (y : E) :
    firstHitLaplaceTransform (P) (T y) lam =
      ∫⁻ ω, firstHitLaplaceWeight (T y) lam ω ∂P := by
  rfl

/-- The countable-fiber definition agrees pointwise under the integral with
the usual `match T ω` expression for a finite stopping time. -/
theorem firstHitLaplaceTransform_eq_lintegral_match
    {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (T : (ℕ → E) → Option ℕ) (lam : ℝ) :
    firstHitLaplaceTransform P T lam =
      ∫⁻ ω, (match T ω with
        | none => 0
        | some t => laplaceWeight lam t) ∂P := by
  unfold firstHitLaplaceTransform
  exact lintegral_congr_ae <| Filter.Eventually.of_forall fun ω =>
    firstHitLaplaceWeight_eq_match T lam ω

/-- Discounted occupation after the first hit, with the discount split into
`exp(-lamT*_y) exp(-lamn)`. -/
def postFirstHitLaplaceVisits {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (lam : ℝ) (y : E) (ω : ℕ → E) : ℝ≥0∞ := by
  classical
  exact match T ω with
    | none => 0
    | some t => laplaceWeight lam t *
        ∑' n : ℕ, laplaceWeight lam n * if ω (t + n) = y then 1 else 0

private theorem laplaceOccupation_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (lam : ℝ) (y : E) :
    Measurable (fun ω : ℕ → E => ∑' n : ℕ,
      laplaceWeight lam n * if ω n = y then (1 : ℝ≥0∞) else 0) := by
  classical
  apply Measurable.tsum
  intro n
  exact measurable_const.mul <| Measurable.ite
    ((measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))
    measurable_const measurable_const

private theorem laplaceOccupationAfterZero_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (lam : ℝ) (y : E) :
    Measurable (fun ω : ℕ → E => ∑' n : ℕ,
      laplaceWeight lam (n + 1) * if ω (n + 1) = y then 1 else 0) := by
  classical
  apply Measurable.tsum
  intro n
  exact measurable_const.mul <| Measurable.ite
    ((measurableSet_singleton y).preimage
      (measurable_pi_apply (n + 1) : Measurable (fun ω : ℕ → E => ω (n + 1))))
    measurable_const measurable_const

private theorem lintegral_laplaceOccupation_eq_tsum
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure (ℕ → E)) (lam : ℝ) (y : E) :
    (∫⁻ ω, ∑' n : ℕ,
      laplaceWeight lam n * if ω n = y then (1 : ℝ≥0∞) else 0 ∂P) =
      ∑' n : ℕ, laplaceWeight lam n * P {ω | ω n = y} := by
  classical
  have hterm (n : ℕ) : Measurable (fun ω : ℕ → E =>
      laplaceWeight lam n * if ω n = y then (1 : ℝ≥0∞) else 0) := by
    exact measurable_const.mul <| Measurable.ite
      ((measurableSet_singleton y).preimage
        (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))
      measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
  apply tsum_congr
  intro n
  have hEvent : MeasurableSet {ω : ℕ → E | ω n = y} :=
    (measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n))
  have hIndicator : (fun ω : ℕ → E =>
      laplaceWeight lam n * if ω n = y then (1 : ℝ≥0∞) else 0) =
      fun ω => laplaceWeight lam n * Set.indicator {ω : ℕ → E | ω n = y}
        (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    by_cases h : ω n = y <;> simp [Set.indicator, h]
  rw [hIndicator, lintegral_const_mul _ (measurable_const.indicator hEvent)]
  rw [lintegral_indicator hEvent]
  simp

private theorem lintegral_laplaceOccupationAfterZero_eq_tsum
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure (ℕ → E)) (lam : ℝ) (y : E) :
    (∫⁻ ω, ∑' n : ℕ,
      laplaceWeight lam (n + 1) * if ω (n + 1) = y then (1 : ℝ≥0∞) else 0 ∂P) =
      ∑' n : ℕ, laplaceWeight lam (n + 1) * P {ω | ω (n + 1) = y} := by
  classical
  have hterm (n : ℕ) : Measurable (fun ω : ℕ → E =>
      laplaceWeight lam (n + 1) * if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) := by
    exact measurable_const.mul <| Measurable.ite
      ((measurableSet_singleton y).preimage
        (measurable_pi_apply (n + 1) : Measurable (fun ω : ℕ → E => ω (n + 1))))
      measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
  apply tsum_congr
  intro n
  have hEvent : MeasurableSet {ω : ℕ → E | ω (n + 1) = y} :=
    (measurableSet_singleton y).preimage
      (measurable_pi_apply (n + 1) : Measurable (fun ω : ℕ → E => ω (n + 1)))
  have hIndicator : (fun ω : ℕ → E =>
      laplaceWeight lam (n + 1) * if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) =
      fun ω => laplaceWeight lam (n + 1) * Set.indicator
        {ω : ℕ → E | ω (n + 1) = y} (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    by_cases h : ω (n + 1) = y <;> simp [Set.indicator, h]
  rw [hIndicator, lintegral_const_mul _ (measurable_const.indicator hEvent)]
  rw [lintegral_indicator hEvent]
  simp

private def natIciEquivLaplace (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun n := ⟨k + n, by omega⟩
  invFun n := n.1 - k
  left_inv n := by simp
  right_inv n := by
    apply Subtype.ext
    exact Nat.add_sub_of_le n.property

private theorem tsum_ite_nat_le_eq_shift_laplace (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' n : ℕ, if k ≤ n then f n else 0) = ∑' n : ℕ, f (k + n) := by
  calc
    (∑' n : ℕ, if k ≤ n then f n else 0) =
        ∑' n : {n : ℕ // k ≤ n}, f n.1 := by
          calc
            (∑' n : ℕ, if k ≤ n then f n else 0) =
                ∑' n : ℕ, Set.indicator {n | k ≤ n} f n := by
                  apply tsum_congr
                  intro n
                  simp [Set.indicator]
            _ = ∑' n : {n : ℕ // k ≤ n}, f n.1 := by
                  symm
                  exact tsum_subtype {n : ℕ | k ≤ n} f
    _ = ∑' n : ℕ, f (k + n) := by
          symm
          exact Equiv.tsum_eq (natIciEquivLaplace k) (fun n => f n.1)

/-- The path-law marginal contract identifies the Laplace-weighted path
occupation with the source kernel series. -/
theorem pathLaplaceGreenPotential_eq_kernel
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (lam : ℝ) (x y : E) :
    pathLaplaceGreenPotential (P x) lam y = kernelLaplaceGreenPotential K lam x y := by
  unfold pathLaplaceGreenPotential kernelLaplaceGreenPotential
  rw [lintegral_laplaceOccupation_eq_tsum]
  exact tsum_congr fun n => by rw [hMarginal x n y]

/-- The positive-time version of the path-law marginal identification. -/
theorem pathLaplaceGreenPotentialStar_eq_kernel
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (lam : ℝ) (x y : E) :
    pathLaplaceGreenPotentialStar (P x) lam y = kernelLaplaceGreenPotentialStar K lam x y := by
  unfold pathLaplaceGreenPotentialStar kernelLaplaceGreenPotentialStar
  rw [lintegral_laplaceOccupationAfterZero_eq_tsum]
  exact tsum_congr fun n => by rw [hMarginal x (n + 1) y]

/-- The discounted diagonal potential splits into its time-zero term and the
positive-time potential, as in `G_λ(y,y)=1+G*_λ(y,y)`. -/
theorem kernelLaplaceGreenPotential_diag_eq_one_add_star
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (lam : ℝ) (y : E) :
    kernelLaplaceGreenPotential K lam y y =
      1 + kernelLaplaceGreenPotentialStar K lam y y := by
  let g : ℕ → ℝ≥0∞ := fun n => laplaceWeight lam n * countableKernelPower K n y y
  change (∑' n : ℕ, g n) = 1 + ∑' n : ℕ,
    laplaceWeight lam (n + 1) * countableKernelPower K (n + 1) y y
  have hsplit := ENNReal.tsum_eq_add_tsum_ite (f := g) 0
  have hg0 : g 0 = 1 := by simp [g, laplaceWeight, countableKernelPower]
  calc
    (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, if n = 0 then 0 else g n := by
      calc
        (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ,
            @ite ℝ≥0∞ (n = 0) (Classical.propDecidable (n = 0)) 0 (g n) := hsplit
        _ = g 0 + ∑' n : ℕ, if n = 0 then 0 else g n := by
            congr 1
            apply tsum_congr
            intro n
            by_cases hn : n = 0 <;> simp [hn]
    _ = 1 + ∑' n : ℕ, laplaceWeight lam (n + 1) *
        countableKernelPower K (n + 1) y y := by
          rw [hg0]
          congr 1
          calc
            (∑' n : ℕ, if n = 0 then 0 else g n) =
                ∑' n : ℕ, if 1 ≤ n then g n else 0 := by
                  apply tsum_congr
                  intro n
                  by_cases hn : n = 0 <;> simp [hn]
            _ = ∑' n : ℕ, g (1 + n) := tsum_ite_nat_le_eq_shift_laplace g 1
            _ = ∑' n : ℕ, laplaceWeight lam (n + 1) *
                  countableKernelPower K (n + 1) y y := by
                  apply tsum_congr
                  intro n
                  simp [g, Nat.add_comm]

private theorem countableKernelPower_row_sum
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hKrow : ∀ x, ∑' y, K x y = 1) :
    ∀ n x, ∑' y, countableKernelPower K n x y = 1 := by
  intro n
  induction n with
  | zero =>
      intro x
      simp [countableKernelPower]
  | succ n ih =>
      intro x
      change ∑' y, ∑' z, countableKernelPower K n x z * K z y = 1
      have hinner (z : E) :
          ∑' y, countableKernelPower K n x z * K z y = countableKernelPower K n x z := by
        rw [ENNReal.tsum_mul_left, hKrow z, mul_one]
      calc
        (∑' y, ∑' z, countableKernelPower K n x z * K z y) =
            ∑' z, ∑' y, countableKernelPower K n x z * K z y := ENNReal.tsum_comm
        _ = ∑' z, countableKernelPower K n x z := by
            apply tsum_congr
            exact hinner
        _ = 1 := ih x

private theorem countableKernelPower_le_one_of_stochastic
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hKrow : ∀ x, ∑' y, K x y = 1) :
    ∀ n x y, countableKernelPower K n x y ≤ 1 := by
  have hRows := countableKernelPower_row_sum K hKrow
  have hKle : ∀ x y, K x y ≤ 1 := by
    intro x y
    calc
      K x y ≤ ∑' z, K x z := ENNReal.le_tsum y
      _ = 1 := hKrow x
  intro n
  induction n with
  | zero =>
      intro x y
      by_cases hxy : x = y <;> simp [countableKernelPower, hxy]
  | succ n ih =>
      intro x y
      change (∑' z, countableKernelPower K n x z * K z y) ≤ 1
      calc
        (∑' z, countableKernelPower K n x z * K z y) ≤
            ∑' z, countableKernelPower K n x z := by
              apply ENNReal.tsum_le_tsum
              intro z
              calc
                countableKernelPower K n x z * K z y ≤
                    countableKernelPower K n x z * 1 :=
                      mul_le_mul_of_nonneg_left (hKle z y) (by simp)
                _ = countableKernelPower K n x z := by simp
        _ = 1 := hRows n x

private theorem laplaceWeight_eq_pow (lam : ℝ) (n : ℕ) :
    laplaceWeight lam n = laplaceWeight lam 1 ^ n := by
  induction n with
  | zero => simp [laplaceWeight]
  | succ n ih =>
      rw [show n + 1 = n + 1 by rfl, laplaceWeight_add lam n 1, ih, pow_succ]

/-- The geometric comparison used in the source to justify convergence of
the discounted Green series. The only kernel assumption is row stochasticity. -/
theorem kernelLaplaceGreenPotentialStar_ne_top_of_stochastic
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hKrow : ∀ x, ∑' y, K x y = 1)
    (lam : ℝ) (hlam : 0 < lam) (x y : E) :
    kernelLaplaceGreenPotentialStar K lam x y ≠ ⊤ := by
  let q := laplaceWeight lam 1
  have hq : q < 1 := by
    have hreal : Real.exp (-lam) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hENN : ENNReal.ofReal (Real.exp (-lam)) < 1 :=
      ENNReal.ofReal_lt_one.mpr hreal
    simpa [q, laplaceWeight] using hENN
  have hqneTop : q ≠ ⊤ := ne_of_lt (lt_trans hq ENNReal.one_lt_top)
  have hqgeom : (∑' n : ℕ, q ^ n) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (tsub_pos_of_lt hq)
  have hbound : kernelLaplaceGreenPotentialStar K lam x y ≤
      q * ∑' n : ℕ, q ^ n := by
    unfold kernelLaplaceGreenPotentialStar
    calc
      (∑' n : ℕ, laplaceWeight lam (n + 1) * countableKernelPower K (n + 1) x y) ≤
          ∑' n : ℕ, q ^ (n + 1) := by
            apply ENNReal.tsum_le_tsum
            intro n
            rw [laplaceWeight_eq_pow lam (n + 1)]
            dsimp [q]
            calc
              q ^ (n + 1) * countableKernelPower K (n + 1) x y ≤
                  q ^ (n + 1) * 1 :=
                    mul_le_mul_of_nonneg_left
                      (countableKernelPower_le_one_of_stochastic K hKrow (n + 1) x y)
                      (by simp)
              _ = q ^ (n + 1) := by simp
      _ = q * ∑' n : ℕ, q ^ n := by
            calc
              (∑' n : ℕ, q ^ (n + 1)) = ∑' n : ℕ, q * q ^ n := by
                apply tsum_congr
                intro n
                rw [pow_succ]
                exact mul_comm _ _
              _ = q * ∑' n : ℕ, q ^ n := ENNReal.tsum_mul_left
  intro htop
  rw [htop] at hbound
  have hmulneTop := ENNReal.mul_ne_top hqneTop hqgeom
  exact hmulneTop (top_le_iff.mp hbound)

/-- Pathwise source decomposition of the discounted occupation after time zero
at the first hit. -/
theorem laplaceVisitCount_afterZero_eq_postFirstHitVisits
    {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (lam : ℝ) (y : E)
    (hFirst : ∀ ω, IsFirstHitTime y T ω) :
    (fun ω : ℕ → E => ∑' n : ℕ,
      laplaceWeight lam (n + 1) * if ω (n + 1) = y then 1 else 0) =
    (fun ω => postFirstHitLaplaceVisits T lam y ω) := by
  funext ω
  classical
  cases hT : T ω with
  | none =>
      have hFirstNone : ∀ n, 0 < n → ω n ≠ y := by
        simpa only [IsFirstHitTime, hT] using hFirst ω
      have hzero : (∑' n : ℕ,
          laplaceWeight lam (n + 1) * if ω (n + 1) = y then 1 else 0) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro n
        simp [hFirstNone (n + 1) (by omega)]
      rw [hzero]
      simp [postFirstHitLaplaceVisits, hT]
  | some t =>
      have hFirstSome := hFirst ω
      simp only [IsFirstHitTime, hT] at hFirstSome
      obtain ⟨htpos, hhit, hbefore⟩ := hFirstSome
      let k := t - 1
      have hk : k + 1 = t := by dsimp [k]; omega
      let f : ℕ → ℝ≥0∞ := fun n =>
        laplaceWeight lam (n + 1) * if ω (n + 1) = y then 1 else 0
      have hzeroBelow (n : ℕ) (hn : ¬ k ≤ n) : f n = 0 := by
        have hnt : n < k := Nat.lt_of_not_ge hn
        have hntime : n + 1 < t := by omega
        simp [f, hbefore (n + 1) (by omega) hntime]
      have hrestrict : (∑' n : ℕ, f n) =
          ∑' n : ℕ, if k ≤ n then f n else 0 := by
        apply tsum_congr
        intro n
        by_cases hn : k ≤ n
        · simp [hn]
        · simp [hn, hzeroBelow n hn]
      have htail : (∑' n : ℕ, if k ≤ n then f n else 0) =
          laplaceWeight lam t * ∑' n : ℕ,
            laplaceWeight lam n * if ω (t + n) = y then 1 else 0 := by
        rw [tsum_ite_nat_le_eq_shift_laplace f k]
        calc
          (∑' n : ℕ, f (k + n)) =
              ∑' n : ℕ, laplaceWeight lam t *
                (laplaceWeight lam n * if ω (t + n) = y then 1 else 0) := by
                  apply tsum_congr
                  intro n
                  simp only [f]
                  have hindex : k + n + 1 = t + n := by omega
                  rw [hindex, laplaceWeight_add lam t n]
                  simp
          _ = laplaceWeight lam t * ∑' n : ℕ,
                laplaceWeight lam n * if ω (t + n) = y then 1 else 0 :=
                  ENNReal.tsum_mul_left
      calc
        (∑' n : ℕ, laplaceWeight lam (n + 1) *
            if ω (n + 1) = y then 1 else 0) = ∑' n : ℕ, f n := rfl
        _ = laplaceWeight lam t * ∑' n : ℕ,
            laplaceWeight lam n * if ω (t + n) = y then 1 else 0 := by
              rw [hrestrict, htail]
        _ = postFirstHitLaplaceVisits T lam y ω := by
              simp [postFirstHitLaplaceVisits, hT]

/-- Weighted strong-Markov interface at `T*_y`. For every nonnegative
measurable functional of the post-hit path, the `F_{T*_y}`-measurable weight
`exp(-lamT*_y)` factors out. This input records the source's strong Markov step;
it is not derived from a general path-chain API here. -/
def StrongMarkovLaplaceAtFirstHit {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ) : Prop :=
  ∀ x y (lam : ℝ) (f : (ℕ → E) → ℝ≥0∞), Measurable f →
    ∫⁻ ω, firstHitLaplaceWeight (T y) lam ω *
      f (pathShiftAtFirstHit (T y) ω) ∂P x =
      (∫⁻ ω, firstHitLaplaceWeight (T y) lam ω ∂P x) * ∫⁻ ω, f ω ∂P y

theorem measurable_firstHitStrongMarkovIntegrand {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (hFirst : IsFirstHitFamily T)
    (y : E) (lam : ℝ) (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun ω => firstHitLaplaceWeight (T y) lam ω *
      f (pathShiftAtFirstHit (T y) ω)) := by
  exact (firstHitLaplaceWeight_measurable T hFirst y lam).mul
    (hf.comp (measurable_pathShiftAtFirstHit_path T hFirst y))

/-- `MarkovGH` (iii)'s discounted Green identity, proved in the displayed
source order: pathwise first-hit decomposition, weighted strong Markov, and
Tonelli for the Green series. -/
theorem kernelLaplaceGreenPotentialStar_eq_diagonal_mul_hitLaplace
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovLaplaceAtFirstHit P T)
    (lam : ℝ) (x y : E) :
    kernelLaplaceGreenPotentialStar K lam x y =
      kernelLaplaceGreenPotential K lam y y * firstHitLaplaceTransform (P x) (T y) lam := by
  rw [← pathLaplaceGreenPotentialStar_eq_kernel K P hMarginal lam x y]
  let f : (ℕ → E) → ℝ≥0∞ := fun ω => ∑' n : ℕ,
    laplaceWeight lam n * if ω n = y then 1 else 0
  have hf : Measurable f := laplaceOccupation_measurable lam y
  have _hStrongIntegrand := measurable_firstHitStrongMarkovIntegrand
    T hFirst y lam f hf
  have hStrong' := hStrong x y lam f hf
  have hPathwise : ∀ ω,
      (∑' n : ℕ, laplaceWeight lam (n + 1) *
        if ω (n + 1) = y then 1 else 0) = postFirstHitLaplaceVisits (T y) lam y ω := by
    intro ω
    simpa using congrFun
      (laplaceVisitCount_afterZero_eq_postFirstHitVisits (T y) lam y
        (fun ω => hFirst y ω)) ω
  have hShift :
      (fun ω => match T y ω with
        | none => 0
        | some t => laplaceWeight lam t * f (pathShiftAtFirstHit (T y) ω)) =ᵐ[P x]
      (fun ω => postFirstHitLaplaceVisits (T y) lam y ω) := by
    filter_upwards with ω
    cases hT : T y ω <;>
      simp [f, postFirstHitLaplaceVisits, pathShiftAtFirstHit, hT]
  have hfint : (∫⁻ ω, f ω ∂P y) = pathLaplaceGreenPotential (P y) lam y := by
    rfl
  have hIntegrand : (fun ω => match T y ω with
      | none => 0
      | some t => laplaceWeight lam t * f (pathShiftAtFirstHit (T y) ω)) =
      (fun ω => firstHitLaplaceWeight (T y) lam ω *
        f (pathShiftAtFirstHit (T y) ω)) := by
    funext ω
    rw [firstHitLaplaceWeight_eq_match]
    cases T y ω <;> simp
  calc
    pathLaplaceGreenPotentialStar (P x) lam y =
        ∫⁻ ω, postFirstHitLaplaceVisits (T y) lam y ω ∂P x := by
          unfold pathLaplaceGreenPotentialStar
          exact lintegral_congr_ae (Filter.Eventually.of_forall hPathwise)
    _ = ∫⁻ ω, (match T y ω with
          | none => 0
          | some t => laplaceWeight lam t * f (pathShiftAtFirstHit (T y) ω)) ∂P x :=
          (lintegral_congr_ae hShift).symm
    _ = ∫⁻ ω, firstHitLaplaceWeight (T y) lam ω *
          f (pathShiftAtFirstHit (T y) ω) ∂P x := by
          exact lintegral_congr (fun ω => congrFun hIntegrand ω)
    _ = (∫⁻ ω, firstHitLaplaceWeight (T y) lam ω ∂P x) * ∫⁻ ω, f ω ∂P y := hStrong'
    _ = firstHitLaplaceTransform (P x) (T y) lam * ∫⁻ ω, f ω ∂P y := by
          rw [← firstHitLaplaceTransform_eq_lintegral_weight (P x) T lam y]
    _ = firstHitLaplaceTransform (P x) (T y) lam * pathLaplaceGreenPotential (P y) lam y := by
          rw [hfint]
    _ = kernelLaplaceGreenPotential K lam y y *
        firstHitLaplaceTransform (P x) (T y) lam := by
          rw [← pathLaplaceGreenPotential_eq_kernel K P hMarginal lam y y]
          exact mul_comm _ _

/-- The quotient form stated in `MarkovGH` (iii). The denominator is finite
by the geometric comparison from row stochasticity, and is nonzero because
it is `1` plus a nonnegative potential. -/
theorem firstHitLaplace_eq_greenStar_div_one_add_diagonal
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hKrow : ∀ x, ∑' y, K x y = 1)
    (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovLaplaceAtFirstHit P T)
    (lam : ℝ) (hlam : 0 < lam) (x y : E) :
    firstHitLaplaceTransform (P x) (T y) lam =
      kernelLaplaceGreenPotentialStar K lam x y /
        (1 + kernelLaplaceGreenPotentialStar K lam y y) := by
  have hstarTop : kernelLaplaceGreenPotentialStar K lam y y ≠ ⊤ :=
    kernelLaplaceGreenPotentialStar_ne_top_of_stochastic K hKrow lam hlam y y
  have hdenTop : 1 + kernelLaplaceGreenPotentialStar K lam y y ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨by simp, hstarTop⟩
  have hdenNe : 1 + kernelLaplaceGreenPotentialStar K lam y y ≠ 0 := by
    have hpos : (1 : ℝ≥0∞) ≤ 1 + kernelLaplaceGreenPotentialStar K lam y y :=
      le_add_right le_rfl
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) hpos)
  have hproduct := kernelLaplaceGreenPotentialStar_eq_diagonal_mul_hitLaplace
    K P T hMarginal hFirst hStrong lam x y
  have hdiag := kernelLaplaceGreenPotential_diag_eq_one_add_star K lam y
  rw [hdiag] at hproduct
  calc
    firstHitLaplaceTransform (P x) (T y) lam =
        (1 + kernelLaplaceGreenPotentialStar K lam y y) *
          firstHitLaplaceTransform (P x) (T y) lam /
          (1 + kernelLaplaceGreenPotentialStar K lam y y) := by
            symm
            rw [mul_comm, ENNReal.mul_div_cancel_right hdenNe hdenTop]
    _ = kernelLaplaceGreenPotentialStar K lam x y /
        (1 + kernelLaplaceGreenPotentialStar K lam y y) := by rw [hproduct]

end ProSto.Markov
