import ProSto.Markov.MeanVisitsIrreducible

/-!
# A source Markov law constructed from stochastic rows

Source: `ch-markov.tex:construct-cm` and `rec-mux-inv`. This instantiates the
primitive conditional Markov contract on the actual canonical construction.
Consequently every mean-return theorem in `MeanVisitsIrreducible` can be
applied from stochastic transition rows alone, using `canonicalSourceLaw`.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem canonical_history_mass
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default : E)
    (n : ℕ) (a : Fin (n + 1) → E) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (pathHistoryCylinder n a) = constructCmEFinitePathWeight ν K n a := by
  have hset : pathHistoryCylinder n a =
      (ProSto.Poisson.nonExplosionPathPrefixE n) ⁻¹' {a} := by
    ext ω
    exact funext_iff.symm
  rw [hset, ← Measure.map_apply
    (ProSto.Poisson.measurable_nonExplosionPathPrefixE n) (measurableSet_singleton a)]
  exact ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder ν hν K hK default n a

/-- The source Markov conditional contract on the constructed trajectory law.
No path-law or one-step identity is supplied as a hypothesis. -/
def canonicalSourceLaw
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (default : E) :
    SourceHomogeneousMarkovPathLaw (E := E) where
  measure := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  probability := inferInstance
  initialLaw := ν
  initialLaw_sum := hν
  transition := K
  transition_row_sum := hK
  initial_atom := by
    intro z
    have hset : {ω : ℕ → E | ω 0 = z} = pathHistoryCylinder 0 (fun _ => z) := by
      ext ω
      constructor
      · intro h i
        have hi : i.val = 0 := by omega
        simpa [hi] using h
      · intro h
        exact h 0
    rw [hset, canonical_history_mass]
    simp [constructCmEFinitePathWeight]
  markov_conditional := by
    classical
    intro n a y hpos
    let law := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
    have hset : sourceHistoryNextEvent n a y = pathHistoryCylinder (n + 1)
        (Fin.snoc (α := fun _ : Fin (n + 2) => E) a y) := by
      ext ω
      constructor
      · rintro ⟨ha, hy⟩ i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hy
        · intro j
          simpa using ha j
      · intro h
        exact ⟨fun j => by simpa using h j.castSucc,
          by simpa using h (Fin.last (n + 1))⟩
    have hprod := constructCmEFinitePathWeight_prefix_last ν K n
      (Fin.snoc (α := fun _ : Fin (n + 2) => E) a y)
    have hjoint : law (sourceHistoryNextEvent n a y) =
        K (a (Fin.last n)) y * law (pathHistoryCylinder n a) := by
      rw [hset, canonical_history_mass, canonical_history_mass]
      simpa [mul_comm] using hprod.symm
    have hfinite : law (pathHistoryCylinder n a) ≠ ⊤ := measure_ne_top _ _
    change law (sourceHistoryNextEvent n a y) / law (pathHistoryCylinder n a) = _
    rw [hjoint, ENNReal.mul_div_cancel_right hpos hfinite]

/-- The pure stochastic-kernel instance with deterministic initial state. -/
def canonicalSourceLawFrom (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x : E) : SourceHomogeneousMarkovPathLaw (E := E) := by
  classical
  exact canonicalSourceLaw (fun z => if z = x then 1 else 0) (by simp) K hK x

@[simp] theorem canonicalSourceLawFrom_initial_self
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    (canonicalSourceLawFrom K hK x).initialLaw x = 1 := by
  classical
  simp [canonicalSourceLawFrom, canonicalSourceLaw]

end ProSto.Markov
