import ProSto.Markov.KernelIteratesAndPaths
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Green-potential decomposition at the first hit

Source: `ch-markov.tex`, theorem `MarkovGH` (ii), proof lines 776–783. The
course writes the positive-time Green potential as the expected number of
visits after the first hit of `y`, then applies the strong Markov property at
`T*_y` and Tonelli.

This file keeps the missing probabilistic interfaces explicit: a path law
whose one-time marginals are the iterated kernel, a pathwise first-hit time,
and the strong-Markov identity at that time for nonnegative measurable path
functionals. No chain law or strong-Markov theorem is constructed here.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The Green potential including time zero, represented by its path-law
occupation sum. -/
def pathGreenPotential {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (y : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ, if ω n = y then (1 : ℝ≥0∞) else 0 ∂P

/-- The positive-time Green potential, represented by visits at times `n+1`.
This corresponds to `G*` in the course. -/
def pathGreenPotentialStar {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : Measure (ℕ → E)) (y : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0 ∂P

/-- Source Green potential `G(x,y)=Σ_{n≥0} P^n(x,y)` from iterated kernel
entries. -/
noncomputable def kernelGreenPotential {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, countableKernelPower K n x y

/-- Source positive-time Green potential `G*(x,y)=Σ_{n≥1}P^n(x,y)`. -/
noncomputable def kernelGreenPotentialStar {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, countableKernelPower K (n + 1) x y

/-- `T*_y` is the first visit to `y` at a strictly positive time. -/
def IsFirstHitTime {E : Type*} (y : E) (T : (ℕ → E) → Option ℕ)
    (ω : ℕ → E) : Prop :=
  match T ω with
  | none => ∀ n, 0 < n → ω n ≠ y
  | some t => 0 < t ∧ ω t = y ∧ ∀ k, 0 < k → k < t → ω k ≠ y

/-- Pathwise first-hit contract for a family `T y`. -/
def IsFirstHitFamily {E : Type*} (T : E → (ℕ → E) → Option ℕ) : Prop :=
  ∀ y ω, IsFirstHitTime y (T y) ω

/-- Event that the first-hit time is finite and the process is at `y` there,
as in the probability factor in the source formula. -/
def firstHitAtYEvent {E : Type*} (T : (ℕ → E) → Option ℕ) (y : E) :
    Set (ℕ → E) := {ω | ∃ t, T ω = some t ∧ ω t = y}

/-- Shift a trajectory to its first-hit time. When there is no hit, leave the
path unchanged; all uses of this branch are masked by the hit event. -/
def pathShiftAtFirstHit {E : Type*} (T : (ℕ → E) → Option ℕ)
    (ω : ℕ → E) : ℕ → E := fun n =>
  match T ω with
  | none => ω n
  | some t => ω (t + n)

/-- Number of visits to `y` on the trajectory shifted to its first hit. -/
def postFirstHitVisits {E : Type*} [DecidableEq E] (T : (ℕ → E) → Option ℕ)
    (y : E) (ω : ℕ → E) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if (T ω).isSome ∧ pathShiftAtFirstHit T ω n = y then (1 : ℝ≥0∞) else 0

private theorem occupation_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (y : E) :
    Measurable (fun ω : ℕ → E => ∑' n : ℕ,
      if ω n = y then (1 : ℝ≥0∞) else 0) := by
  classical
  apply Measurable.tsum
  intro n
  exact Measurable.ite
    ((measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))
    measurable_const measurable_const

private theorem lintegral_visitCount_eq_tsum
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure (ℕ → E)) (y : E) :
    (∫⁻ ω, ∑' n : ℕ, if ω n = y then (1 : ℝ≥0∞) else 0 ∂P) =
      ∑' n : ℕ, P {ω | ω n = y} := by
  classical
  have hterm (n : ℕ) : Measurable (fun ω : ℕ → E =>
      if ω n = y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite ((measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))
      measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
  apply tsum_congr
  intro n
  have hEvent : MeasurableSet {ω : ℕ → E | ω n = y} :=
    (measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n))
  have hIndicator : (fun ω : ℕ → E =>
      if ω n = y then (1 : ℝ≥0∞) else 0) =
      Set.indicator {ω : ℕ → E | ω n = y} (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : ω n = y <;> simp [Set.indicator, h]
  rw [hIndicator, lintegral_indicator hEvent]
  simp

private theorem lintegral_visitCount_afterZero_eq_tsum
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure (ℕ → E)) (y : E) :
    (∫⁻ ω, ∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0 ∂P) =
      ∑' n : ℕ, P {ω | ω (n + 1) = y} := by
  classical
  have hterm (n : ℕ) : Measurable (fun ω : ℕ → E =>
      if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite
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
      if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) =
      Set.indicator {ω : ℕ → E | ω (n + 1) = y} (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : ω (n + 1) = y <;> simp [Set.indicator, h]
  rw [hIndicator, lintegral_indicator hEvent]
  simp

private def natIciEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun n := ⟨k + n, by omega⟩
  invFun n := n.1 - k
  left_inv n := by simp
  right_inv n := by
    apply Subtype.ext
    exact Nat.add_sub_of_le n.property

private theorem tsum_ite_nat_le_eq_shift (f : ℕ → ℝ≥0∞) (k : ℕ) :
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
          exact Equiv.tsum_eq (natIciEquiv k) (fun n => f n.1)

/-- Tonelli and the path marginal identities identify the path occupation
potentials with the kernel Green potentials. -/
theorem pathGreenPotential_eq_kernelGreenPotential
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (x y : E) :
    pathGreenPotential (P x) y = kernelGreenPotential K x y := by
  unfold pathGreenPotential kernelGreenPotential
  calc
    (∫⁻ ω, ∑' n : ℕ, if ω n = y then (1 : ℝ≥0∞) else 0 ∂P x) =
        ∑' n : ℕ, P x {ω | ω n = y} := lintegral_visitCount_eq_tsum (P x) y
    _ = ∑' n : ℕ, countableKernelPower K n x y :=
      tsum_congr fun n => hMarginal x n y

/-- Tonelli and the positive-time path marginal identities identify the
positive-time path occupation potential with the source `G*`. -/
theorem pathGreenPotentialStar_eq_kernelGreenPotentialStar
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (x y : E) :
    pathGreenPotentialStar (P x) y = kernelGreenPotentialStar K x y := by
  unfold pathGreenPotentialStar kernelGreenPotentialStar
  calc
    (∫⁻ ω, ∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0 ∂P x) =
        ∑' n : ℕ, P x {ω | ω (n + 1) = y} :=
          lintegral_visitCount_afterZero_eq_tsum (P x) y
    _ = ∑' n : ℕ, countableKernelPower K (n + 1) x y :=
      tsum_congr fun n => hMarginal x (n + 1) y

/-- First-hit decomposition of the positive-time occupation count. Before the
first hit all terms vanish; the remaining terms are exactly the trajectory
shifted to `T*_y`. -/
theorem visitCount_afterZero_eq_postFirstHitVisits
    {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (y : E)
    (hFirst : ∀ ω, IsFirstHitTime y T ω) :
    (fun ω : ℕ → E => ∑' n : ℕ,
      if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) =
    (fun ω => postFirstHitVisits T y ω) := by
  funext ω
  classical
  obtain hTfirst := hFirst ω
  cases hT : T ω with
  | none =>
      simp only [IsFirstHitTime, hT] at hTfirst
      have hzero : (∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro n
        have hne := hTfirst (n + 1) (by omega)
        simp [hne]
      rw [hzero]
      simp [postFirstHitVisits, hT]
  | some t =>
      simp only [IsFirstHitTime, hT] at hTfirst
      obtain ⟨htpos, hhit, hbefore⟩ := hTfirst
      let k := t - 1
      have hk : k + 1 = t := by dsimp [k]; omega
      let f : ℕ → ℝ≥0∞ := fun n => if ω (n + 1) = y then 1 else 0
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
          ∑' n : ℕ, if ω (t + n) = y then (1 : ℝ≥0∞) else 0 := by
        rw [tsum_ite_nat_le_eq_shift f k]
        apply tsum_congr
        intro n
        simp only [f]
        have hindex : k + n + 1 = t + n := by omega
        rw [hindex]
      calc
        (∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0)
            = ∑' n : ℕ, f n := by
                rfl
        _ = ∑' n : ℕ, if ω (t + n) = y then (1 : ℝ≥0∞) else 0 := by
                rw [hrestrict, htail]
        _ = postFirstHitVisits T y ω := by
                simp [postFirstHitVisits, pathShiftAtFirstHit, hT]

/-- The strong-Markov property at `T*_y`, stated for arbitrary nonnegative
measurable path functionals rather than assuming the Green-potential identity
itself. This is the conditional-law step used in the source decomposition. -/
def StrongMarkovAtFirstHit {E : Type*} [MeasurableSpace E] [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ) : Prop :=
  ∀ x y (f : (ℕ → E) → ℝ≥0∞), AEMeasurable f (P y) →
    ∫⁻ ω, if (T y ω).isSome then f (pathShiftAtFirstHit (T y) ω) else 0 ∂P x =
      P x {ω | (T y ω).isSome} * ∫⁻ ω, f ω ∂P y

/-- The central source equality in `MarkovGH` (ii), proved in the source order:
rewrite `G*(x,y)` as visits after the first hit, apply strong Markov at `T*_y`,
and identify both Green potentials with kernel powers by Tonelli. -/
theorem kernelGreenPotentialStar_eq_kernelGreenPotential_mul_hitProbability
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (x y : E) :
    kernelGreenPotentialStar K x y =
      kernelGreenPotential K y y * P x (firstHitAtYEvent (T y) y) := by
  rw [← pathGreenPotentialStar_eq_kernelGreenPotentialStar K P hMarginal x y]
  let f : (ℕ → E) → ℝ≥0∞ := fun ω => ∑' n : ℕ,
    if ω n = y then (1 : ℝ≥0∞) else 0
  have hf : AEMeasurable f (P y) := (occupation_measurable y).aemeasurable
  have hStrong' := hStrong x y f hf
  have hTail :
      (fun ω => if (T y ω).isSome then f (pathShiftAtFirstHit (T y) ω) else 0) =ᵐ[P x]
      (fun ω => postFirstHitVisits (T y) y ω) := by
    filter_upwards with ω
    cases hT : T y ω <;>
      simp [f, postFirstHitVisits, pathShiftAtFirstHit, hT]
  have hEvent : {ω | (T y ω).isSome} = firstHitAtYEvent (T y) y := by
    ext ω
    cases hT : T y ω with
    | none => simp [firstHitAtYEvent, hT]
    | some t =>
        have hret := hFirst y ω
        simp only [IsFirstHitTime, hT] at hret
        simp [firstHitAtYEvent, hT, hret.2.1]
  have hPathwise : ∀ ω,
      (∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) =
        postFirstHitVisits (T y) y ω := by
    intro ω
    simpa using congrFun
      (visitCount_afterZero_eq_postFirstHitVisits (T y) y (fun ω => hFirst y ω)) ω
  have hfint : (∫⁻ ω, f ω ∂P y) = pathGreenPotential (P y) y := by
    rfl
  calc
    pathGreenPotentialStar (P x) y =
        ∫⁻ ω, postFirstHitVisits (T y) y ω ∂P x := by
          unfold pathGreenPotentialStar
          exact lintegral_congr_ae (Filter.Eventually.of_forall hPathwise)
    _ = ∫⁻ ω, if (T y ω).isSome then f (pathShiftAtFirstHit (T y) ω) else 0 ∂P x :=
          (lintegral_congr_ae hTail).symm
    _ = P x {ω | (T y ω).isSome} * ∫⁻ ω, f ω ∂P y := hStrong'
    _ = P x {ω | (T y ω).isSome} * pathGreenPotential (P y) y := by
          rw [hfint]
    _ = P x (firstHitAtYEvent (T y) y) * pathGreenPotential (P y) y := by
          rw [hEvent]
    _ = kernelGreenPotential K y y * P x (firstHitAtYEvent (T y) y) := by
          rw [← pathGreenPotential_eq_kernelGreenPotential K P hMarginal y y]
          exact mul_comm _ _

end ProSto.Markov
