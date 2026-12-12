import ProSto.Markov.ConstructCmGeneralStoppingTimeCylinderSum

/-!
# Measurability of the finite stopped-state event

Source: `ch-markov.tex:634–649`, where the event `{T<∞, X_T=x}` is used in
the conditioning. On the canonical path space, this file derives its
`F_T`-measurability from the finite fibers `{T=t}` and the natural filtration;
the state-at-time coordinate on each fiber is not postulated measurable.
-/

open MeasureTheory

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E]

/-- The event that the stopping time is finite and its stopped state is `x`.
On the infinite fiber the event is false by definition. -/
def constructCmFiniteStoppedEndpoint
    (T : (ℕ → E) → WithTop ℕ) (x : E) : Set (ℕ → E) :=
  {ω | T ω ≠ ⊤ ∧ constructCmRandomTimeShift T x ω 0 = x}

/-- At a finite horizon, the finite stopped-endpoint event intersected with
`{T≤i}` is the union over times `t≤i` of `{T=t, X_t=x}`. -/
theorem constructCmFiniteStoppedEndpoint_inter_le_eq_iUnion
    (T : (ℕ → E) → WithTop ℕ) (x : E) (i : ℕ) :
    constructCmFiniteStoppedEndpoint T x ∩ {ω | T ω ≤ (i : WithTop ℕ)} =
      ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ) ∧ ω t = x ∧ t ≤ i} := by
  classical
  ext ω
  constructor
  · rintro ⟨⟨hFinite, hX⟩, hle⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hFinite
    have hT : T ω = (t : WithTop ℕ) := ht.symm
    have hti : t ≤ i := by
      have : (t : WithTop ℕ) ≤ (i : WithTop ℕ) := by simpa [hT] using hle
      exact WithTop.coe_le_coe.mp this
    have hX' : ω t = x := by
      simpa [constructCmRandomTimeShift, hT] using hX
    exact Set.mem_iUnion.mpr ⟨t, ⟨hT, hX', hti⟩⟩
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    rcases ht with ⟨hT, hX, hti⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change T ω ≠ ⊤
        rw [hT]
        exact WithTop.coe_ne_top
      · simpa [constructCmRandomTimeShift, hT] using hX
    · change T ω ≤ (i : WithTop ℕ)
      rw [hT]
      exact_mod_cast hti

/-- Coordinate `X_t=x` is measurable in the natural filtration at time `t`.
This is proved by pulling back the last-coordinate singleton along the full
prefix map. -/
private theorem measurableSet_coordinate_eq_at_time
    (t : ℕ) (x : E) :
    MeasurableSet[constructCmNaturalPathFiltration (E := E) t]
      {ω : ℕ → E | ω t = x} := by
  change MeasurableSet[MeasurableSpace.comap
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) MeasurableSpace.pi]
    {ω : ℕ → E | ω t = x}
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{a : Fin (t + 1) → E | a (Fin.last t) = x}, ?_, ?_⟩
  · exact (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last t))
  · ext ω
    simp [ProSto.Poisson.nonExplosionPathPrefixE]

/-- The finite stopped-endpoint event is measurable in the stopped sigma
algebra of any stopping time for the canonical natural filtration. -/
theorem measurableSet_constructCmFiniteStoppedEndpoint
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (x : E) :
    MeasurableSet[hT.measurableSpace] (constructCmFiniteStoppedEndpoint T x) := by
  classical
  change MeasurableSet[⨆ n, constructCmNaturalPathFiltration (E := E) n]
      (constructCmFiniteStoppedEndpoint T x) ∧
    ∀ i, MeasurableSet[constructCmNaturalPathFiltration (E := E) i]
      (constructCmFiniteStoppedEndpoint T x ∩ {ω | T ω ≤ (i : WithTop ℕ)})
  constructor
  · rw [show constructCmFiniteStoppedEndpoint T x =
        ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ) ∧ ω t = x} by
      ext ω
      constructor
      · rintro ⟨hFinite, hX⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hFinite
        have hTval : T ω = (t : WithTop ℕ) := ht.symm
        have hAt : ω t = x := by
          simpa [constructCmRandomTimeShift, hTval] using hX
        exact Set.mem_iUnion.mpr ⟨t, ⟨hTval, hAt⟩⟩
      · intro h
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
        rcases ht with ⟨hTval, hAt⟩
        refine ⟨?_, ?_⟩
        · change T ω ≠ ⊤
          rw [hTval]
          exact WithTop.coe_ne_top
        · simpa [constructCmRandomTimeShift, hTval] using hAt]
    apply MeasurableSet.iUnion
    intro t
    rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · exact (le_iSup (fun n => constructCmNaturalPathFiltration (E := E) n) t)
        _ (hT.measurableSet_eq t)
    · exact (le_iSup (fun n => constructCmNaturalPathFiltration (E := E) n) t)
        _ (measurableSet_coordinate_eq_at_time t x)
  · intro i
    rw [constructCmFiniteStoppedEndpoint_inter_le_eq_iUnion]
    apply MeasurableSet.iUnion
    intro t
    by_cases hti : t ≤ i
    · have hFiber : MeasurableSet[constructCmNaturalPathFiltration (E := E) i]
          {ω | T ω = (t : WithTop ℕ)} :=
        (constructCmNaturalPathFiltration (E := E)).mono hti _
          (hT.measurableSet_eq t)
      have hCoord := (constructCmNaturalPathFiltration (E := E)).mono hti _
        (measurableSet_coordinate_eq_at_time t x)
      have hEq : {ω | T ω = (t : WithTop ℕ) ∧ ω t = x ∧ t ≤ i} =
          {ω | T ω = (t : WithTop ℕ)} ∩ {ω | ω t = x} := by
        ext ω
        simp [hti]
      rw [hEq]
      exact hFiber.inter hCoord
    · have hEmpty : {ω | T ω = (t : WithTop ℕ) ∧ ω t = x ∧ t ≤ i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hle⟩
        exact hti hle
      rw [hEmpty]
      exact @MeasurableSet.empty (ℕ → E)
        (constructCmNaturalPathFiltration (E := E) i)

end ProSto.Markov
