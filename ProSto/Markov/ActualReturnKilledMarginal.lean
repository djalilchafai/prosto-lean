import ProSto.Markov.InvariantWeightKilledMinimality

/-!
# Actual killed marginals before the first positive return

Source: `ch-markov.tex:inv-irr`, lines 1858–1867. This module derives, on the
constructed chain itself, the initial killed marginal and the killed forward
recursion. The transition identity comes from the source weak Markov property;
no killed recursion, cylinder law, or return-time property is an input.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The actual probability `Pˣ(Xₙ=y,T*_x>n)`. -/
def actualReturnKilledMarginal (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x : E) (n : ℕ) (y : E) : ℝ≥0∞ :=
  (canonicalSourceLawFrom K hK x).measure
    (visitBeforeReturnEvent (fun n ω => ω n) (actualFirstReturn x) n y)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Extending a survival history by one time kills precisely a return at
that new time. -/
theorem before_actualFirstReturn_succ (x : E) (ω : ℕ → E) (n : ℕ) :
    beforeReturnTime (actualFirstReturn x) (n + 1) ω ↔
      beforeReturnTime (actualFirstReturn x) n ω ∧ ω (n + 1) ≠ x := by
  simp only [before_actualFirstReturn_iff]
  constructor
  · intro h
    exact ⟨fun k hk hkn => h k hk (by omega), h (n + 1) (by omega) le_rfl⟩
  · rintro ⟨h, hnext⟩ k hk hkn
    by_cases hle : k ≤ n
    · exact h k hk hle
    · have heq : k = n + 1 := by omega
      simpa [heq] using hnext

/-- The time-zero killed marginal is the deterministic starting mass. -/
theorem actualReturnKilledMarginal_zero [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x y : E) :
    actualReturnKilledMarginal K hK x 0 y = if y = x then 1 else 0 := by
  have hset : visitBeforeReturnEvent (fun n ω => ω n) (actualFirstReturn x) 0 y =
      {ω : ℕ → E | ω 0 = y} := by
    ext ω
    change (beforeReturnTime (actualFirstReturn x) 0 ω ∧ ω 0 = y) ↔ ω 0 = y
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [before_actualFirstReturn_iff]
      intro k hk hkn
      omega
  unfold actualReturnKilledMarginal
  rw [hset, (canonicalSourceLawFrom K hK x).initial_atom y]
  by_cases hy : y = x <;> simp [canonicalSourceLawFrom, canonicalSourceLaw, hy]

/-- Weak Markov on the survival event, partitioned by the state at its final
observed time, gives the killed forward equation. -/
theorem actualReturnKilledMarginal_succ [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) (n : ℕ) (y : E) :
    actualReturnKilledMarginal K hK x (n + 1) y =
      if y = x then 0 else ∑' z, K z y * actualReturnKilledMarginal K hK x n z := by
  classical
  let L := canonicalSourceLawFrom K hK x
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hK x
  have hStep := sourceChain_actualFirstReturn_step L x hx
  by_cases hy : y = x
  · subst y
    have hset : visitBeforeReturnEvent (fun n ω => ω n)
        (actualFirstReturn x) (n + 1) x = ∅ := by
      ext ω
      simp [visitBeforeReturnEvent, before_actualFirstReturn_succ]
    simp [actualReturnKilledMarginal, hset]
  · rw [ite_eq_right hy]
    let slices : E → Set (ℕ → E) := fun z =>
      {ω | beforeReturnTime (actualFirstReturn x) n ω ∧ ω n = z ∧ ω (n + 1) = y}
    have hslices (z : E) : MeasurableSet (slices z) :=
      (measurableSet_before_actualFirstReturn x n).inter
        (((measurableSet_singleton z).preimage (measurable_pi_apply n)).inter
          ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1))))
    have hdisj : Pairwise (Function.onFun Disjoint slices) := by
      intro z w hzw
      change Disjoint (slices z) (slices w)
      rw [Set.disjoint_left]
      intro ω hz hw
      exact hzw (hz.2.1.symm.trans hw.2.1)
    have hset : visitBeforeReturnEvent (fun n ω => ω n)
        (actualFirstReturn x) (n + 1) y = ⋃ z, slices z := by
      ext ω
      simp only [visitBeforeReturnEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
        before_actualFirstReturn_succ]
      constructor
      · rintro ⟨⟨hb, _⟩, hnext⟩
        exact ⟨ω n, hb, rfl, hnext⟩
      · rintro ⟨z, hb, hz, hnext⟩
        exact ⟨⟨hb, by simpa [hnext] using hy⟩, hnext⟩
    change L.measure (visitBeforeReturnEvent (fun n ω => ω n)
      (actualFirstReturn x) (n + 1) y) = _
    rw [hset, measure_iUnion hdisj hslices]
    apply tsum_congr
    intro z
    exact hStep n z y

/-- The occupation in the course equals the sum of the actual killed
marginals, by the previously proved Tonelli identity. -/
theorem meanVisits_eq_tsum_actualReturnKilledMarginal
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x y : E) :
    meanVisitsBeforeReturn (canonicalSourceLawFrom K hK x).measure
      (fun n ω => ω n) (actualFirstReturn x) y =
      ∑' n, actualReturnKilledMarginal K hK x n y := by
  exact meanVisitsBeforeReturn_eq_eventSum (canonicalSourceLawFrom K hK x).measure
    (fun n ω => ω n) (actualFirstReturn x)
    (measurableSet_before_actualFirstReturn x) (fun n => measurable_pi_apply n) y

end ProSto.Markov
