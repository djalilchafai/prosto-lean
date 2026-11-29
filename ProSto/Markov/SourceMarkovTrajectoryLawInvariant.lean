import ProSto.Markov.SourceInhomogeneousMarkovHistory

/-! The finite-history Markov property depends only on the trajectory law
(`ch-markov.tex`, line 138). -/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Passing to the trajectory law preserves the Markov condition on all
positive finite histories. -/
theorem isMarkovOnHistories_iff_trajectory (P : Measure Ω) (X : ℕ → Ω → E)
    (hX : ∀ n, Measurable (X n)) : IsMarkovOnHistories P X ↔
      IsMarkovOnHistories (P.map (fun ω n => X n ω)) (fun n (p : ℕ → E) => p n) := by
  let f : Ω → ℕ → E := fun ω n => X n ω
  have hf : Measurable f := measurable_pi_iff.mpr hX
  let atom (n : ℕ) (y : E) : Set (ℕ → E) := {p | p n = y}
  let hist (n : ℕ) (x : ℕ → E) : Set (ℕ → E) :=
    sequenceHistoryEvent (fun n (p : ℕ → E) => p n) x n
  have ha (n : ℕ) (y : E) : MeasurableSet (atom n y) := by
    have he : atom n y = (fun p : ℕ → E => p n) ⁻¹' {y} := by ext p; simp [atom]
    rw [he]
    exact (measurableSet_singleton y).preimage (measurable_pi_apply n)
  have hh (n : ℕ) (x : ℕ → E) : MeasurableSet (hist n x) := by
    have eq : hist n x = ⋂ i : Fin (n + 1), atom i (x i) := by
      ext p
      change (∀ k ≤ n, p k = x k) ↔ _
      rw [mem_iInter]
      exact ⟨fun h i => h i (Nat.le_of_lt_succ i.isLt),
        fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
    rw [eq]
    exact MeasurableSet.iInter fun i => ha i (x i)
  have cond_map (A C : Set (ℕ → E)) (hA : MeasurableSet A) (hC : MeasurableSet C) :
      (P.map f)[A | C] = P[f ⁻¹' A | f ⁻¹' C] := by
    rw [cond_apply hC, cond_apply (hf hC), Measure.map_apply hf hC,
      Measure.map_apply hf (hC.inter hA), preimage_inter]
  change (∀ n x, 0 < P (f ⁻¹' hist n x) → ∀ y,
    P[f ⁻¹' atom (n+1) y | f ⁻¹' hist n x] =
      P[f ⁻¹' atom (n+1) y | f ⁻¹' atom n (x n)]) ↔
    (∀ n x, 0 < (P.map f) (hist n x) → ∀ y,
      (P.map f)[atom (n+1) y | hist n x] = (P.map f)[atom (n+1) y | atom n (x n)])
  simp only [Measure.map_apply hf (hh _ _), cond_map _ _ (ha _ _) (hh _ _),
    cond_map _ _ (ha _ _) (ha _ _)]

/-- Processes with the same trajectory law have the same Markov property,
even on different underlying probability spaces. -/
theorem isMarkovOnHistories_iff_of_same_trajectory_law (P : Measure Ω) (Q : Measure Ω')
    (X : ℕ → Ω → E) (Y : ℕ → Ω' → E) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n))
    (hLaw : P.map (fun ω n => X n ω) = Q.map (fun ω n => Y n ω)) :
    IsMarkovOnHistories P X ↔ IsMarkovOnHistories Q Y := by
  rw [isMarkovOnHistories_iff_trajectory P X hX,
    isMarkovOnHistories_iff_trajectory Q Y hY, hLaw]

end ProSto.Markov
