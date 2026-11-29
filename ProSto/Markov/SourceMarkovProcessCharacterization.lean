import ProSto.Markov.GeneralProcessMarkovToPathLaw
import ProSto.Markov.ConstructCmCanonicalMarginals

/-!
# Original-source characterization on an arbitrary probability space

Source: `ch-markov.tex:line-191`, the theorem at 191–220, using the primitive
homogeneous conditional Markov definition at 105–137. The process structure
below bundles only that original definition, its measurable trajectory,
initial law and stochastic rows. No cylinder, power marginal, shifted law or
strong Markov identity is a field. The proof first derives prefix products
from the conditional rule, then identifies the entire trajectory law.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The original homogeneous source chain data on an arbitrary sample space.
The conditional transition rule is imposed only on positive-mass histories,
as prescribed by the chapter's null-event convention. -/
structure SourceMarkovProcess (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] where
  measure : Measure Ω
  probability : IsProbabilityMeasure measure
  trajectory : Ω → ℕ → E
  measurable_trajectory : Measurable trajectory
  initialLaw : E → ℝ≥0∞
  initialLaw_sum : ∑' z, initialLaw z = 1
  transition : E → E → ℝ≥0∞
  transition_row_sum : ∀ z, ∑' y, transition z y = 1
  initial_atom : ∀ z, measure {ω | trajectory ω 0 = z} = initialLaw z
  markov_conditional : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
    measure {ω | ∀ i : Fin (n + 1), trajectory ω i.val = a i} ≠ 0 →
      measure {ω | (∀ i : Fin (n + 1), trajectory ω i.val = a i) ∧ trajectory ω (n + 1) = y} /
        measure {ω | ∀ i : Fin (n + 1), trajectory ω i.val = a i} = transition (a (Fin.last n)) y

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSingletonClass E] in
/-- Coordinate measurability is derived from the measurable source process. -/
theorem sourceMarkovProcess_coordinate_measurable (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measurable (fun ω => S.trajectory ω n) :=
  (measurable_pi_apply n).comp S.measurable_trajectory

omit [Countable E] in
private theorem sourceProcess_history_measurable (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet (pathHistoryCylinder n a) := by
  have hset : pathHistoryCylinder n a =
      ⋂ i : Fin (n + 1), {ω : ℕ → E | ω i.val = a i} := by
    ext ω
    simp [pathHistoryCylinder]
  rw [hset]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_singleton (a i)).preimage (measurable_pi_apply i.val))

/-- The image trajectory law satisfies the primitive source Markov condition;
its conditional rule is transferred through measurable pullbacks. -/
def sourceMarkovProcess_pathLaw (S : SourceMarkovProcess Ω E) :
    SourceHomogeneousMarkovPathLaw (E := E) := by
  let := S.probability
  exact {
    measure := Measure.map S.trajectory S.measure
    probability := by infer_instance
    initialLaw := S.initialLaw
    initialLaw_sum := S.initialLaw_sum
    transition := S.transition
    transition_row_sum := S.transition_row_sum
    initial_atom := by
      intro z
      have hs : MeasurableSet {ω : ℕ → E | ω 0 = z} :=
        (measurableSet_singleton z).preimage (measurable_pi_apply 0)
      rw [Measure.map_apply S.measurable_trajectory hs]
      exact S.initial_atom z
    markov_conditional := by
      intro n a y hpos
      have hhistory : (Measure.map S.trajectory S.measure) (pathHistoryCylinder n a) =
          S.measure {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} := by
        rw [Measure.map_apply S.measurable_trajectory (sourceProcess_history_measurable n a)]
        rfl
      have hnext : (Measure.map S.trajectory S.measure) (sourceHistoryNextEvent n a y) =
          S.measure {ω | (∀ i : Fin (n + 1), S.trajectory ω i.val = a i) ∧
            S.trajectory ω (n + 1) = y} := by
        have hs : MeasurableSet (sourceHistoryNextEvent n a y) :=
          (sourceProcess_history_measurable n a).inter
            ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1)))
        rw [Measure.map_apply S.measurable_trajectory hs]
        rfl
      rw [hnext, hhistory]
      exact S.markov_conditional n a y (by rw [← hhistory]; exact hpos)
  }

/-- The source prefix product, including null cylinders, derived from the
original process conditional rule on arbitrary Ω. -/
theorem sourceMarkovProcess_prefix_probability (S : SourceMarkovProcess Ω E)
    (n : ℕ) (a : Fin (n + 1) → E) :
    S.measure {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} =
      S.initialLaw (a 0) * ∏ i : Fin n,
        S.transition (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) := by
  have h := sourceMarkovPathLaw_historyCylinder_eq_weight (sourceMarkovProcess_pathLaw S) n a
  change (Measure.map S.trajectory S.measure) (pathHistoryCylinder n a) = _ at h
  rw [Measure.map_apply S.measurable_trajectory (sourceProcess_history_measurable n a)] at h
  exact h

/-- The complete trajectory law is determined by the original initial law
and transition kernel, as in line-191. -/
theorem sourceMarkovProcess_map_eq_canonical (S : SourceMarkovProcess Ω E) (default : E) :
    Measure.map S.trajectory S.measure =
      ProSto.Poisson.nonExplosionConstructCmPathLaw S.initialLaw S.initialLaw_sum
        S.transition S.transition_row_sum default := by
  exact sourceMarkovPathLaw_eq_constructCm (sourceMarkovProcess_pathLaw S) default

/-- Two source processes, even on different sample spaces, have the same
trajectory law whenever their original initial law and kernel agree. -/
theorem sourceMarkovProcess_law_unique
    {Ω' : Type*} [MeasurableSpace Ω']
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hν : S.initialLaw = R.initialLaw) (hK : S.transition = R.transition) :
    Measure.map S.trajectory S.measure = Measure.map R.trajectory R.measure := by
  have hprefix (n : ℕ) (a : Fin (n + 1) → E) :
      (Measure.map S.trajectory S.measure) (pathHistoryCylinder n a) =
        (Measure.map R.trajectory R.measure) (pathHistoryCylinder n a) := by
    rw [Measure.map_apply S.measurable_trajectory (sourceProcess_history_measurable n a),
      Measure.map_apply R.measurable_trajectory (sourceProcess_history_measurable n a)]
    change S.measure {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} =
      R.measure {ω | ∀ i : Fin (n + 1), R.trajectory ω i.val = a i}
    rw [sourceMarkovProcess_prefix_probability, sourceMarkovProcess_prefix_probability, hν, hK]
  have hfinite : (Measure.map S.trajectory S.measure) Set.univ ≠ ⊤ := by
    let := S.probability
    rw [Measure.map_apply S.measurable_trajectory MeasurableSet.univ]
    simp
  exact pathMeasure_eq_of_all_finiteCoordinate_marginals _ _ hfinite
    (fun s => map_finiteCoordinates_eq_of_prefixAtom_eq _ _ s hprefix)

end ProSto.Markov
