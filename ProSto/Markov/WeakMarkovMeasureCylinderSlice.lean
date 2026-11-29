import ProSto.Markov.MeanVisitsKernelTransition
import ProSto.Markov.WeakMarkovCylinderSlice

/-!
# From a path-space cylinder law to the weak-Markov survival slice

Source: the finite-history cylinder chaining formula in `ch-markov.tex`,
lines 119–127, and its use in `rec-mux-inv` (ii), lines 1787–1799.

Mathlib's `IsProjectiveLimit.measure_cylinder` gives the cylinder probabilities
of a trajectory measure that is already supplied. Mathlib does not construct
that trajectory measure from the projective family in the local version used
here. This module therefore assumes an explicit path-space representation
`μ(cylinder h) = cylinderMass h`; it derives the survival-event decomposition
and the measure-level `WeakMarkovBeforeReturnStep` from that representation
and the finite-cylinder chain rule. The measure extension problem remains
separate.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The event that a trajectory has the prescribed values through time `n`. -/
def pathHistoryCylinder {E : Type*} (n : ℕ) (h : Fin (n + 1) → E) :
    Set (ℕ → E) := {ω | ∀ i : Fin (n + 1), ω i.val = h i}

/-- Append one state to a finite (nondependent) history. -/
def appendFiniteHistory {E : Type*} (n : ℕ) (h : Fin (n + 1) → E) (y : E) :
    Fin (n + 2) → E := Fin.snoc (α := fun _ : Fin (n + 2) => E) h y

/-- Finite histories that survive through time `n` and end at `z`. -/
def SurvivingHistorySlice {E : Type*} (x z : E) (n : ℕ) :=
  {h : Fin (n + 1) → E // survivingHistory x n h ∧ h (Fin.last n) = z}

/-- A trajectory measure represented by consistent finite cylinder masses
which satisfy the source's one-step chaining formula. -/
structure MarkovPathMeasureRepresentation (E : Type*) [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] where
  pathMeasure : Measure (ℕ → E)
  finiteCylinderLaw : FiniteCylinderMarkovLaw E
  cylinderMeasure_eq_mass : ∀ n h,
    pathMeasure (pathHistoryCylinder n h) = finiteCylinderLaw.cylinderMass n h

/-- Pointwise first-return contract. It is intentionally stated for a single
path, so the source law `Pˣ` may require it only almost surely. -/
def FirstReturnTimeAt {Ω E : Type*} (X : ℕ → Ω → E) (x : E)
    (T : Ω → Option ℕ) (ω : Ω) : Prop :=
  X 0 ω = x ∧ match T ω with
    | none => ∀ n, 0 < n → X n ω ≠ x
    | some t => 0 < t ∧ X t ω = x ∧ ∀ k, 0 < k → k < t → X k ω ≠ x

/-- A first-return time is strictly after `n` exactly when the path has avoided
`x` at every positive time through `n`. -/
private theorem beforeReturn_iff_avoidedThrough
    {E : Type*} (x : E) (T : (ℕ → E) → Option ℕ)
    (n : ℕ) (ω : ℕ → E)
    (hFirst : FirstReturnTimeAt (fun n ω => ω n) x T ω) :
    beforeReturnTime T n ω ↔
      ∀ i : Fin (n + 1), 0 < i.val → ω i.val ≠ x := by
  classical
  obtain ⟨_hStart, hReturn⟩ := hFirst
  cases hT : T ω with
  | none =>
      simp only [hT] at hReturn
      simp only [beforeReturnTime, hT, true_iff]
      intro i hi
      exact hReturn i.val hi
  | some t =>
      simp only [hT] at hReturn
      obtain ⟨htpos, hHit, hNoEarlier⟩ := hReturn
      constructor
      · intro hnt i hi
        have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.is_lt
        have hnt' : n < t := by simpa [beforeReturnTime, hT] using hnt
        exact hNoEarlier i.val hi (lt_of_le_of_lt hi_le hnt')
      · intro hAvoid
        by_contra hnt
        have hnt' : ¬ n < t := by simpa [beforeReturnTime, hT] using hnt
        have htn : t ≤ n := Nat.le_of_not_gt hnt'
        let i : Fin (n + 1) := ⟨t, Nat.lt_succ_of_le htn⟩
        have hi : 0 < i.val := by simpa [i] using htpos
        have hne := hAvoid i hi
        exact hne (by simpa [i] using hHit)

/-- On the first-return survival event with endpoint `z`, the trajectory is
in exactly one cylinder indexed by a surviving finite history ending at `z`.
-/
private theorem survivingSlice_eq_iUnion_cylinders
    {E : Type*} (x z : E) (T : (ℕ → E) → Option ℕ)
    (n : ℕ) (ω : ℕ → E)
    (hFirst : FirstReturnTimeAt (fun n ω => ω n) x T ω) :
    (beforeReturnTime T n ω ∧ ω n = z) ↔
      ω ∈ Set.iUnion (fun h : SurvivingHistorySlice x z n => pathHistoryCylinder n h.val) := by
  classical
  constructor
  · intro hω
    have hAvoid := (beforeReturn_iff_avoidedThrough x T n ω hFirst).mp hω.1
    have hStart := hFirst.1
    let h : Fin (n + 1) → E := fun i => ω i.val
    have hGood : survivingHistory x n h ∧ h (Fin.last n) = z := by
      constructor
      · constructor
        · simpa [h] using hStart
        · intro i hi
          exact hAvoid i hi
      · simpa [h] using hω.2
    refine Set.mem_iUnion.mpr ⟨⟨h, hGood⟩, ?_⟩
    intro i
    rfl
  · intro hω
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hω
    have hGood := h.property.1
    have hEnd : h.val (Fin.last n) = z := h.property.2
    have hCyl : ∀ i : Fin (n + 1), ω i.val = h.val i := by
      simpa [pathHistoryCylinder] using hh
    refine ⟨(beforeReturn_iff_avoidedThrough x T n ω hFirst).mpr ?_, ?_⟩
    · intro i hi
      have hiω := hCyl i
      rw [hiω]
      exact hGood.2 i hi
    · have hωlast := hCyl (Fin.last n)
      simpa [hEnd] using hωlast

/-- The same decomposition with one extra prescribed coordinate `y`. -/
private theorem survivingJointSlice_eq_iUnion_cylinders
    {E : Type*} (x z y : E) (T : (ℕ → E) → Option ℕ)
    (n : ℕ) (ω : ℕ → E)
    (hFirst : FirstReturnTimeAt (fun n ω => ω n) x T ω) :
    (beforeReturnTime T n ω ∧ ω n = z ∧ ω (n + 1) = y) ↔
      ω ∈ Set.iUnion (fun h : SurvivingHistorySlice x z n =>
        pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y)) := by
  classical
  constructor
  · intro hω
    have hAvoid := (beforeReturn_iff_avoidedThrough x T n ω hFirst).mp hω.1
    have hStart := hFirst.1
    let h : Fin (n + 1) → E := fun i => ω i.val
    have hGood : survivingHistory x n h ∧ h (Fin.last n) = z := by
      constructor
      · constructor
        · simpa [h] using hStart
        · intro i hi
          exact hAvoid i hi
      · simpa [h] using hω.2.1
    refine Set.mem_iUnion.mpr ⟨⟨h, hGood⟩, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [appendFiniteHistory, Fin.snoc_last] using hω.2.2
    · simpa [appendFiniteHistory, Fin.snoc_castSucc, h]
        using (show ω j.val = ω j.val from rfl)
  · intro hω
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hω
    have hGood := h.property.1
    have hAvoid := hGood.2
    have hEnd := h.property.2
    have hCyl : ∀ i : Fin (n + 2), ω i.val = appendFiniteHistory n h.val y i := by
      simpa [pathHistoryCylinder] using hh
    have hPrefix (i : Fin (n + 1)) : ω i.val = h.val i := by
      have hi := hCyl i.castSucc
      simpa [appendFiniteHistory, Fin.snoc_castSucc] using hi
    have hLast := hCyl (Fin.last (n + 1))
    have hNext : ω (n + 1) = y := by
      simpa [appendFiniteHistory, Fin.snoc_last] using hLast
    refine ⟨(beforeReturn_iff_avoidedThrough x T n ω hFirst).mpr ?_, ?_, hNext⟩
    · intro i hi
      rw [hPrefix i]
      exact hAvoid i hi
    · calc
        ω n = h.val (Fin.last n) := by simpa using hPrefix (Fin.last n)
        _ = z := hEnd

/-- The cylinder probabilities of the histories in a survival slice sum to
the probability of the corresponding survival-and-endpoint event. -/
private theorem survivingSlice_measure_eq_sum
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (L : MarkovPathMeasureRepresentation E) (x z : E)
    (T : (ℕ → E) → Option ℕ)
    (hFirst : ∀ᵐ ω ∂L.pathMeasure,
      FirstReturnTimeAt (fun n ω => ω n) x T ω) (n : ℕ) :
    L.pathMeasure {ω | beforeReturnTime T n ω ∧ ω n = z} =
      ∑' h : SurvivingHistorySlice x z n, L.finiteCylinderLaw.cylinderMass n h.val := by
  classical
  letI : Countable (Fin (n + 1) → E) := inferInstance
  letI : Countable (SurvivingHistorySlice x z n) :=
    Subtype.val_injective.countable
  have hSetAE : {ω | beforeReturnTime T n ω ∧ ω n = z} =ᵐ[L.pathMeasure]
      Set.iUnion (fun h : SurvivingHistorySlice x z n => pathHistoryCylinder n h.val) := by
    filter_upwards [hFirst] with ω hω
    exact propext (survivingSlice_eq_iUnion_cylinders x z T n ω hω)
  rw [measure_congr hSetAE]
  have hDisj : Pairwise (Function.onFun Disjoint fun h : SurvivingHistorySlice x z n =>
      pathHistoryCylinder n h.val) := by
    intro h₁ h₂ hne
    change Disjoint (pathHistoryCylinder n h₁.val) (pathHistoryCylinder n h₂.val)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    apply Subtype.ext
    funext i
    exact (hω₁ i).symm.trans (hω₂ i)
  have hMeas (h : SurvivingHistorySlice x z n) :
      MeasurableSet (pathHistoryCylinder n h.val) := by
    rw [show pathHistoryCylinder n h.val =
      Set.iInter (fun i : Fin (n + 1) => {ω | ω i.val = h.val i}) by
        ext ω
        simp [pathHistoryCylinder]]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton (h.val i)).preimage (measurable_pi_apply i.val)
  rw [measure_iUnion hDisj hMeas]
  apply tsum_congr
  intro h
  exact L.cylinderMeasure_eq_mass n h.val

/-- Cylinder chaining gives the measure-level one-step weak-Markov identity
on `{T*_x>n, X_n=z}`. This is precisely the formerly assumed
`WeakMarkovBeforeReturnStep`, now derived from a path-space cylinder
representation and the finite-history chaining rule. -/
theorem weakMarkovBeforeReturnStep_of_pathMeasureRepresentation
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (L : MarkovPathMeasureRepresentation E) (x : E)
    (T : (ℕ → E) → Option ℕ)
    (hFirst : ∀ᵐ ω ∂L.pathMeasure,
      FirstReturnTimeAt (fun n ω => ω n) x T ω) :
    WeakMarkovBeforeReturnStep L.pathMeasure (fun n ω => ω n) T
      L.finiteCylinderLaw.kernel := by
  classical
  intro n z y
  letI : Countable (Fin (n + 1) → E) := inferInstance
  letI : Countable (SurvivingHistorySlice x z n) :=
    Subtype.val_injective.countable
  have hJointAE : {ω | beforeReturnTime T n ω ∧ ω n = z ∧ ω (n + 1) = y}
      =ᵐ[L.pathMeasure] Set.iUnion (fun h : SurvivingHistorySlice x z n =>
        pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y)) := by
    filter_upwards [hFirst] with ω hω
    exact propext (survivingJointSlice_eq_iUnion_cylinders x z y T n ω hω)
  have hBaseMass := survivingSlice_measure_eq_sum L x z T hFirst n
  rw [measure_congr hJointAE]
  have hDisj : Pairwise (Function.onFun Disjoint fun h : SurvivingHistorySlice x z n =>
      pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y)) := by
    intro h₁ h₂ hne
    change Disjoint (pathHistoryCylinder (n + 1) (appendFiniteHistory n h₁.val y))
      (pathHistoryCylinder (n + 1) (appendFiniteHistory n h₂.val y))
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    apply Subtype.ext
    funext i
    calc
      h₁.val i = appendFiniteHistory n h₁.val y i.castSucc := by
        simp [appendFiniteHistory, Fin.snoc_castSucc]
      _ = ω i.val := (hω₁ i.castSucc).symm
      _ = appendFiniteHistory n h₂.val y i.castSucc := hω₂ i.castSucc
      _ = h₂.val i := by simp [appendFiniteHistory, Fin.snoc_castSucc]
  have hMeas (h : SurvivingHistorySlice x z n) :
      MeasurableSet (pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y)) := by
    rw [show pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y) =
      Set.iInter (fun i : Fin (n + 2) =>
        {ω : ℕ → E | ω i.val = appendFiniteHistory n h.val y i}) by
          ext ω
          simp [pathHistoryCylinder]]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton (appendFiniteHistory n h.val y i)).preimage
      (measurable_pi_apply i.val)
  rw [measure_iUnion hDisj hMeas]
  calc
    (∑' h : SurvivingHistorySlice x z n,
        L.pathMeasure (pathHistoryCylinder (n + 1) (appendFiniteHistory n h.val y)))
        = ∑' h : SurvivingHistorySlice x z n,
            L.finiteCylinderLaw.cylinderMass (n + 1) (appendFiniteHistory n h.val y) := by
              apply tsum_congr
              intro h
              exact L.cylinderMeasure_eq_mass (n + 1) (appendFiniteHistory n h.val y)
    _ = ∑' h : SurvivingHistorySlice x z n,
          L.finiteCylinderLaw.kernel z y * L.finiteCylinderLaw.cylinderMass n h.val := by
            apply tsum_congr
            intro h
            have hChain := L.finiteCylinderLaw.chainRule n h.val y
            simpa [appendFiniteHistory, h.property.2] using hChain
    _ = L.finiteCylinderLaw.kernel z y *
          (∑' h : SurvivingHistorySlice x z n,
            L.finiteCylinderLaw.cylinderMass n h.val) := ENNReal.tsum_mul_left
    _ = L.finiteCylinderLaw.kernel z y *
          L.pathMeasure {ω | beforeReturnTime T n ω ∧ ω n = z} := by
            rw [hBaseMass]

end ProSto.Markov
