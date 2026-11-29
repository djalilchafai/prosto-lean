import ProSto.Markov.ConstructCmGeneralStoppingTimeShiftedLaw

/-!
# From the source one-step Markov condition to the canonical path law

Source: `ch-markov.tex:105–127, 191–214`. The course defines a homogeneous
Markov chain by conditional transition probabilities on positive-probability
finite history atoms, then states the cylinder product law. This module makes
that primitive conditional-probability condition explicit on the trajectory
space, derives the cylinder product (including null history fibers), and uses
the audited finite-dimensional/π-system extension to identify the path law
with the law built by `construct-cm`. It assumes neither the cylinder chain
rule nor the strong Markov property.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The joint event of a complete prefix history and the next state `y`. -/
def sourceHistoryNextEvent (n : ℕ) (a : Fin (n + 1) → E) (y : E) : Set (ℕ → E) :=
  pathHistoryCylinder n a ∩ {ω | ω (n + 1) = y}

/-- The source's homogeneous Markov condition on path space: conditional on a
positive-probability finite history, the next-state conditional probability
is the transition kernel evaluated at the last state. The quotient is the
ordinary conditional probability of the two events on this discrete space. -/
structure SourceHomogeneousMarkovPathLaw where
  measure : Measure (ℕ → E)
  probability : IsProbabilityMeasure measure
  initialLaw : E → ℝ≥0∞
  initialLaw_sum : ∑' x, initialLaw x = 1
  transition : E → E → ℝ≥0∞
  transition_row_sum : ∀ x, ∑' y, transition x y = 1
  initial_atom : ∀ x,
    measure {ω | ω 0 = x} = initialLaw x
  markov_conditional : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
    measure (pathHistoryCylinder n a) ≠ 0 →
      measure (sourceHistoryNextEvent n a y) /
        measure (pathHistoryCylinder n a) = transition (a (Fin.last n)) y

/-- The source conditional-probability contract implies the one-step
unnormalized factorization on every positive history atom. -/
theorem sourceMarkovPathLaw_joint_eq_kernel_mul_of_positive
    (L : SourceHomogeneousMarkovPathLaw (E := E))
    (n : ℕ) (a : Fin (n + 1) → E) (y : E)
    (hpos : L.measure (pathHistoryCylinder n a) ≠ 0) :
    L.measure (sourceHistoryNextEvent n a y) =
      L.transition (a (Fin.last n)) y * L.measure (pathHistoryCylinder n a) := by
  letI := L.probability
  have hfinite : L.measure (pathHistoryCylinder n a) ≠ ⊤ := by
    have hbound : L.measure (pathHistoryCylinder n a) ≤ 1 := by
      calc
        L.measure (pathHistoryCylinder n a) ≤ L.measure Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hbound (by norm_num))
  have hcond := L.markov_conditional n a y hpos
  have hcancel :
      (L.measure (sourceHistoryNextEvent n a y) /
        L.measure (pathHistoryCylinder n a)) *
          L.measure (pathHistoryCylinder n a) =
        L.measure (sourceHistoryNextEvent n a y) :=
    ENNReal.div_mul_cancel hpos hfinite
  calc
    L.measure (sourceHistoryNextEvent n a y) =
        (L.measure (sourceHistoryNextEvent n a y) /
          L.measure (pathHistoryCylinder n a)) *
            L.measure (pathHistoryCylinder n a) := hcancel.symm
    _ = L.transition (a (Fin.last n)) y *
          L.measure (pathHistoryCylinder n a) := by rw [hcond]

/-- A null history has a null one-step extension, since the extension event
is a subset of its history event. -/
theorem sourceMarkovPathLaw_joint_eq_zero_of_zero_history
    (L : SourceHomogeneousMarkovPathLaw (E := E))
    (n : ℕ) (a : Fin (n + 1) → E) (y : E)
    (hzero : L.measure (pathHistoryCylinder n a) = 0) :
    L.measure (sourceHistoryNextEvent n a y) = 0 := by
  apply le_antisymm
  · apply le_trans (measure_mono ?_) (le_of_eq hzero)
    intro ω hω
    exact hω.1
  · exact bot_le

/-- Appending one state to the finite product multiplies its path weight by
the transition out of the previous endpoint. -/
theorem constructCmEFinitePathWeight_prefix_last
    (ν : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (n : ℕ)
    (b : Fin (n + 2) → E) :
    constructCmEFinitePathWeight ν K n (fun i => b i.castSucc) *
        K (b (Fin.last n).castSucc) (b (Fin.last (n + 1))) =
      constructCmEFinitePathWeight ν K (n + 1) b := by
  classical
  unfold constructCmEFinitePathWeight
  conv_rhs => rw [Fin.prod_univ_castSucc]
  simp only
  ac_rfl

/-- The recursive finite-cylinder product follows from the conditional
Markov definition, with a separate argument for zero-probability prefixes. -/
theorem sourceMarkovPathLaw_historyCylinder_eq_weight
    (L : SourceHomogeneousMarkovPathLaw (E := E)) :
    ∀ n (a : Fin (n + 1) → E),
      L.measure (pathHistoryCylinder n a) =
        constructCmEFinitePathWeight L.initialLaw L.transition n a := by
  classical
  intro n
  induction n with
  | zero =>
      intro a
      let x := a ⟨0, by omega⟩
      have hEvent : pathHistoryCylinder 0 a = {ω | ω 0 = x} := by
        ext ω
        constructor
        · intro h
          exact h ⟨0, by omega⟩
        · intro h i
          have hi : i = (⟨0, by omega⟩ : Fin 1) := Fin.ext (by omega)
          subst i
          exact h
      rw [hEvent, L.initial_atom x]
      simp [constructCmEFinitePathWeight, x]
  | succ n ih =>
      intro a
      let aPrev : Fin (n + 1) → E := fun i => a i.castSucc
      let y := a (Fin.last (n + 1))
      have hEvent : pathHistoryCylinder (n + 1) a =
          sourceHistoryNextEvent n aPrev y := by
        ext ω
        constructor
        · intro hω
          constructor
          · intro i
            have hi := hω i.castSucc
            simpa [aPrev, Fin.snoc_castSucc] using hi
          · have hlast := hω (Fin.last (n + 1))
            simpa [y] using hlast
        · rintro ⟨hPrev, hNext⟩ i
          refine Fin.lastCases ?_ ?_ i
          · simpa [y] using hNext
          · intro j
            have hj := hPrev j
            simpa [aPrev, Fin.snoc_castSucc] using hj
      let snocPath : Fin (n + 2) → E :=
        Fin.snoc (α := fun _ : Fin (n + 2) => E) aPrev y
      have hSnoc : a = snocPath := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocPath, y, Fin.snoc_last]
        · intro j
          simp [snocPath, aPrev, Fin.snoc_castSucc]
      by_cases hzero : L.measure (pathHistoryCylinder n aPrev) = 0
      · rw [hEvent, sourceMarkovPathLaw_joint_eq_zero_of_zero_history L n aPrev y hzero]
        have hWeight := constructCmEFinitePathWeight_prefix_last
          L.initialLaw L.transition n a
        rw [← hWeight, ← ih aPrev, hzero]
        simp
      · have hpos : L.measure (pathHistoryCylinder n aPrev) ≠ 0 := hzero
        rw [hEvent,
          sourceMarkovPathLaw_joint_eq_kernel_mul_of_positive L n aPrev y hpos]
        calc
          L.transition (aPrev (Fin.last n)) y *
              L.measure (pathHistoryCylinder n aPrev) =
              constructCmEFinitePathWeight L.initialLaw L.transition n aPrev *
                L.transition (aPrev (Fin.last n)) y := by
                  rw [ih aPrev]
                  ac_rfl
          _ = constructCmEFinitePathWeight L.initialLaw L.transition (n + 1) a := by
            have hWeight := constructCmEFinitePathWeight_prefix_last
              L.initialLaw L.transition n a
            simpa [aPrev, y] using hWeight

/-- The trajectory law of any path-space process satisfying the source's
positive-history homogeneous Markov condition is exactly the law built by
`construct-cm`. This is the source bridge from the definition at
`ch-markov.tex:105–127` to the canonical path-space argument. -/
theorem sourceMarkovPathLaw_eq_constructCm
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (default : E) :
    L.measure = ProSto.Poisson.nonExplosionConstructCmPathLaw
      L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default := by
  letI := L.probability
  have hPrefix (n : ℕ) (a : Fin (n + 1) → E) :
      L.measure (pathHistoryCylinder n a) =
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default)
          (pathHistoryCylinder n a) := by
    rw [sourceMarkovPathLaw_historyCylinder_eq_weight L n a]
    rw [show pathHistoryCylinder n a =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {a} by
          ext ω
          simp only [pathHistoryCylinder, Set.mem_setOf_eq, Set.mem_preimage,
            Set.mem_singleton_iff, ProSto.Poisson.nonExplosionPathPrefixE]
          constructor
          · intro h
            funext i
            exact h i
          · intro h i
            exact congrFun h i]
    rw [← Measure.map_apply
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n)
      (measurableSet_singleton a)]
    exact (ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
      L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default n a).symm
  have hMarginal : ∀ s : Finset ℕ,
      (L.measure.map (Finset.restrict s)) =
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default).map
            (Finset.restrict s) := by
    intro s
    exact map_finiteCoordinates_eq_of_prefixAtom_eq L.measure
      (ProSto.Poisson.nonExplosionConstructCmPathLaw
        L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default)
      s (hPrefix)
  have hFinite : L.measure Set.univ ≠ ⊤ := by
    rw [measure_univ]
    norm_num
  exact pathMeasure_eq_of_all_finiteCoordinate_marginals L.measure
    (ProSto.Poisson.nonExplosionConstructCmPathLaw
      L.initialLaw L.initialLaw_sum L.transition L.transition_row_sum default)
    hFinite hMarginal

end ProSto.Markov
