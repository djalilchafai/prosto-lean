import ProSto.Markov.ConstructCmUniformRecursion

/-!
# Finite-dimensional path law of the inverse-CDF recursion

Source: `ch-markov.tex`, theorem `construct-cm`, lines 1075–1097. The preceding
module proves the transition identity on each finite history cylinder. This
file iterates that identity to obtain the source finite-path probability
`ν(x₀) P(x₀,x₁) ⋯ P(xₙ₋₁,xₙ)`.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

/-- The source probability assigned to a finite state path. -/
noncomputable def constructCmFinitePathWeight
    (ν : ℕ → ℝ≥0∞) (P : ℕ → ℕ → ℝ≥0∞)
    (n : ℕ) (a : Fin (n + 1) → ℕ) : ℝ≥0∞ :=
  ν (a ⟨0, by omega⟩) *
    ∏ i : Fin n,
      P (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)

/-- Every finite path of the recursion has the source product probability. -/
theorem constructCmHistory_singleton_probability
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) (a : Fin (n + 1) → ℕ) :
    uniformSequenceMeasure
      {ω | constructCmHistory ν hν P hP n ω = a} =
      constructCmFinitePathWeight ν P n a := by
  induction n with
  | zero =>
      let x := a ⟨0, by omega⟩
      have hInitial := constructCmState_zero_map_law ν hν P hP
      have hInitialAtom :
          (Measure.map (fun ω => constructCmState ν hν P hP ω 0)
            uniformSequenceMeasure) {x} = ν x := by
        rw [hInitial, inverseCdfMassLaw, Measure.sum_apply _ (measurableSet_singleton x)]
        rw [tsum_eq_single x]
        · simp [Measure.smul_apply]
        · intro z hzx
          simp [hzx]
      have hEvent : {ω | constructCmHistory ν hν P hP 0 ω = a} =
          {ω | constructCmState ν hν P hP ω 0 = x} := by
        ext ω
        change (fun i : Fin 1 => constructCmState ν hν P hP ω i.val) = a ↔ _
        rw [funext_iff]
        constructor
        · intro h
          exact h 0
        · intro h i
          fin_cases i
          simpa [x] using h
      rw [hEvent]
      calc
        uniformSequenceMeasure {ω | constructCmState ν hν P hP ω 0 = x} =
            (Measure.map (fun ω => constructCmState ν hν P hP ω 0)
              uniformSequenceMeasure) {x} := by
                symm
                exact Measure.map_apply (measurable_constructCmState ν hν P hP 0)
                  (measurableSet_singleton x)
        _ = ν x := hInitialAtom
        _ = constructCmFinitePathWeight ν P 0 a := by
              simp [constructCmFinitePathWeight, x]
  | succ n ih =>
      let aPrev : Fin (n + 1) → ℕ := fun i => a i.castSucc
      let y := a ⟨n + 1, by omega⟩
      have hEvent : {ω | constructCmHistory ν hν P hP (n + 1) ω = a} =
          {ω | constructCmHistory ν hν P hP n ω = aPrev ∧
            constructCmState ν hν P hP ω (n + 1) = y} := by
        ext ω
        change (fun i : Fin (n + 1 + 1) =>
          constructCmState ν hν P hP ω i.val) = a ↔
          ((fun i : Fin (n + 1) => constructCmState ν hν P hP ω i.val) = aPrev ∧
            constructCmState ν hν P hP ω (n + 1) = y)
        rw [funext_iff, funext_iff]
        constructor
        · intro h
          constructor
          · intro i
            exact h i.castSucc
          · have hh := h (Fin.last (n + 1))
            have hLast : Fin.last (n + 1) = (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) := Fin.ext rfl
            simpa [y, hLast] using hh
        · intro h i
          refine Fin.lastCases ?_ ?_ i
          · have hLast : Fin.last (n + 1) = ⟨n + 1, by omega⟩ := Fin.ext rfl
            rw [hLast]
            exact h.2
          · intro j
            exact h.1 j
      rw [hEvent, constructCmHistory_joint_transition_atom ν hν P hP n aPrev y]
      have hHistoryMeas : Measurable (fun ω => constructCmHistory ν hν P hP n ω) := by
        apply measurable_pi_iff.mpr
        intro i
        exact measurable_constructCmState ν hν P hP i.val
      calc
        (Measure.map (fun ω => constructCmHistory ν hν P hP n ω)
          uniformSequenceMeasure) {aPrev} * P (aPrev ⟨n, by omega⟩) y =
            uniformSequenceMeasure {ω | constructCmHistory ν hν P hP n ω = aPrev} *
              P (aPrev ⟨n, by omega⟩) y := by
                rw [Measure.map_apply hHistoryMeas (measurableSet_singleton aPrev)]
                rfl
        _ = constructCmFinitePathWeight ν P n aPrev *
              P (aPrev ⟨n, by omega⟩) y := by rw [ih]
        _ = constructCmFinitePathWeight ν P (n + 1) a := by
              unfold constructCmFinitePathWeight
              conv_rhs => rw [Fin.prod_univ_castSucc]
              simp only [aPrev, y]
              ac_rfl

end ProSto.Markov
