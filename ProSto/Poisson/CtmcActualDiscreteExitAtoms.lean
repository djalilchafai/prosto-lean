import ProSto.Poisson.CtmcActualContinuousJumps

/-! The positive geometric holding count in the printed `carac-L` proof is
computed from the actual first exit and the primitive finite Markov cylinders. -/
open MeasureTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

theorem sourceCtmcFirstExitIndex_eq_succ_iff {E : Type*} (z : ℕ → E) (m : ℕ) :
    sourceCtmcFirstExitIndex z = ((m+1 : ℕ) : WithTop ℕ) ↔
      (∀ j, j ≤ m → z j = z 0) ∧ z (m+1) ≠ z 0 := by
  rw [← sourceCtmcEmbeddedIndex_one]
  constructor
  · intro h
    have hs := sourceCtmcEmbeddedIndex_spec z 1 (m+1) h
    have hz : sourceCtmcChangeCount z m = 0 := by have := hs.2 m (by omega); omega
    refine ⟨(sourceCtmcChangeCount_zero_iff_constant z m).mp hz, ?_⟩
    exact sourceCtmcEmbeddedIndex_next_state_ne z 0 0 (m+1) (by simp) h
  · rintro ⟨hc, he⟩
    have hz := (sourceCtmcChangeCount_zero_iff_constant z m).mpr hc
    have hsucc : sourceCtmcChangeCount z (m+1) = 1 := by
      rw [sourceCtmcChangeCount_succ, hz]
      simp [hc m le_rfl, he]
    have hle := (sourceCtmcEmbeddedIndex_le_iff z 1 (m+1)).mpr (by omega)
    cases hv : sourceCtmcEmbeddedIndex z 1 with
    | top => simp [hv] at hle
    | coe v =>
      have hvle : v ≤ m+1 := WithTop.coe_le_coe.mp (hv ▸ hle)
      have hvgt : m < v := by
        by_contra hh
        have hc' := (sourceCtmcEmbeddedIndex_le_iff z 1 m).mp
          (hv ▸ (WithTop.coe_le_coe.mpr (show v ≤ m by omega)))
        omega
      have hve : v = m+1 := by omega
      simpa [hve] using hv

def sourceCtmcExitHistory {E : Type*} (x y : E) (m : ℕ) : Fin (m+2) → E :=
  fun i => if i.val ≤ m then x else y

def sourceCtmcFirstExitAtom {E : Type*} (x y : E) (m : ℕ) : Set (ℕ → E) :=
  {z | z 0 = x ∧ sourceCtmcFirstExitIndex z = ((m+1 : ℕ) : WithTop ℕ) ∧ z (m+1) = y}

theorem sourceCtmcFirstExitAtom_eq_cylinder {E : Type*} (x y : E) (hxy : y ≠ x) (m : ℕ) :
    sourceCtmcFirstExitAtom x y m = pathHistoryCylinder (m+1) (sourceCtmcExitHistory x y m) := by
  ext z
  change (z 0 = x ∧ sourceCtmcFirstExitIndex z = ((m+1 : ℕ) : WithTop ℕ) ∧ z (m+1) = y) ↔ _
  rw [sourceCtmcFirstExitIndex_eq_succ_iff]
  constructor
  · rintro ⟨h0, ⟨hc, he⟩, hlast⟩ i
    by_cases hi : i.val ≤ m
    · simpa [sourceCtmcExitHistory, hi] using (hc i.val hi).trans h0
    · have hilast : i.val = m+1 := by omega
      simpa [sourceCtmcExitHistory, hi, hilast] using hlast
  · intro h
    have h0 : z 0 = x := by simpa [sourceCtmcExitHistory] using h 0
    have hc : ∀ j, j ≤ m → z j = z 0 := by
      intro j hj
      have hi := h ⟨j, by omega⟩
      simp only [sourceCtmcExitHistory, ite_eq_left hj] at hi
      exact hi.trans h0.symm
    have hlast : z (m+1) = y := by
      simpa [sourceCtmcExitHistory] using h (Fin.last (m+1))
    exact ⟨h0, ⟨hc, by simpa [h0, hlast] using hxy⟩, hlast⟩

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcExitHistory_weight (ν : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (x y : E) (m : ℕ) :
    constructCmEFinitePathWeight ν K (m+1) (sourceCtmcExitHistory x y m) =
      ν x * K x x ^ m * K x y := by
  rw [← constructCmEFinitePathWeight_prefix_last]
  have hp : (fun i : Fin (m+1) => sourceCtmcExitHistory x y m i.castSucc) = fun _ => x := by
    funext i
    simp [sourceCtmcExitHistory, show i.val ≤ m by omega]
  rw [hp]
  simp [constructCmEFinitePathWeight, sourceCtmcExitHistory]

/-- The raw actual exit atom formula includes every null and zero-transition
fiber; it is not a conditional-law premise. -/
theorem sourceCtmcFirstExitAtom_measure (L : SourceHomogeneousMarkovPathLaw (E := E))
    (x y : E) (hxy : y ≠ x) (m : ℕ) :
    L.measure (sourceCtmcFirstExitAtom x y m) =
      L.initialLaw x * L.transition x x ^ m * L.transition x y := by
  rw [sourceCtmcFirstExitAtom_eq_cylinder x y hxy m,
    sourceMarkovPathLaw_historyCylinder_eq_weight,
    sourceCtmcExitHistory_weight]

theorem sourceCtmcFirstExitAtom_measurable (x y : E) (hxy : y ≠ x) (m : ℕ) :
    MeasurableSet (sourceCtmcFirstExitAtom x y m) := by
  rw [sourceCtmcFirstExitAtom_eq_cylinder x y hxy m]
  have he : pathHistoryCylinder (m+1) (sourceCtmcExitHistory x y m) =
      ⋂ i : Fin (m+2), {z : ℕ → E | z i.val = sourceCtmcExitHistory x y m i} := by
    ext z
    simp [pathHistoryCylinder]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)

end ProSto.Poisson
