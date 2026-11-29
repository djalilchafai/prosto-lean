import ProSto.Markov.ReversibleFinitePathWeights
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-!
# Reversibility and time reversal on arbitrary source sample spaces

Source: `ch-markov.tex:2945–2956`, item (i). Finite-path atom probabilities
are derived from the primitive conditional Markov rule. The converse uses
the genuine canonical source process, so the universal chain claim is not
vacuous. No cylinder-product or path-law formula is an input.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
universe u
variable {Ω : Type*} {E : Type u} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The actual finite-dimensional trajectory distribution. -/
def sourceFiniteTrajectoryLaw (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measure (Fin (n + 1) → E) :=
  S.measure.map (fun ω i => S.trajectory ω i.val)

/-- The actual distribution with time reversed at the same finite horizon. -/
def sourceReversedTrajectoryLaw (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measure (Fin (n + 1) → E) :=
  S.measure.map (fun ω i => S.trajectory ω i.rev.val)

private theorem sourceFiniteTrajectoryLaw_atom (S : SourceMarkovProcess Ω E)
    (n : ℕ) (a : Fin (n + 1) → E) :
    sourceFiniteTrajectoryLaw S n {a} =
      constructCmEFinitePathWeight S.initialLaw S.transition n a := by
  rw [sourceFiniteTrajectoryLaw, Measure.map_apply
    (measurable_pi_iff.mpr (fun i => sourceMarkovProcess_coordinate_measurable S i.val))
    (measurableSet_singleton a)]
  have hs : (fun ω i => S.trajectory ω i.val) ⁻¹' {a} =
      {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
  rw [hs]
  exact sourceMarkovProcess_prefix_probability S n a

private theorem sourceReversedTrajectoryLaw_atom (S : SourceMarkovProcess Ω E)
    (n : ℕ) (a : Fin (n + 1) → E) :
    sourceReversedTrajectoryLaw S n {a} =
      constructCmEFinitePathWeight S.initialLaw S.transition n (fun i => a i.rev) := by
  rw [sourceReversedTrajectoryLaw, Measure.map_apply
    (measurable_pi_iff.mpr (fun i => sourceMarkovProcess_coordinate_measurable S i.rev.val))
    (measurableSet_singleton a)]
  have hs : (fun ω i => S.trajectory ω i.rev.val) ⁻¹' {a} =
      {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i.rev} := by
    ext ω
    change ((fun i => S.trajectory ω i.rev.val) = a) ↔ _
    constructor
    · intro h i
      simpa using congrFun h i.rev
    · intro h
      funext i
      simpa using h i.rev
  rw [hs]
  exact sourceMarkovProcess_prefix_probability S n (fun i => a i.rev)

/-- For any source chain, detailed balance is equivalent to all its actual
finite-horizon trajectory laws being invariant under time reversal. -/
theorem sourceMarkovProcess_reversible_iff_time_reversal
    (S : SourceMarkovProcess Ω E) :
    SourceDetailedBalance S.initialLaw S.transition ↔
      ∀ n, sourceFiniteTrajectoryLaw S n = sourceReversedTrajectoryLaw S n := by
  constructor
  · intro h n
    apply Measure.ext_of_singleton
    intro a
    rw [sourceFiniteTrajectoryLaw_atom, sourceReversedTrajectoryLaw_atom]
    exact sourceDetailedBalance_finitePathWeight_reverse _ _ h n a
  · intro h x y
    let a : Fin 2 → E := ![x, y]
    have ha := congrArg (fun μ : Measure (Fin 2 → E) => μ {a}) (h 1)
    rw [sourceFiniteTrajectoryLaw_atom, sourceReversedTrajectoryLaw_atom] at ha
    simpa [constructCmEFinitePathWeight, a, Fin.prod_univ_succ] using ha

/-- The source universal formulation, with existence supplied by construct-cm. -/
theorem source_reversible_iff_every_chain_time_reversal
    (μ : E → ℝ≥0∞) (hμ : ∑' x, μ x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    SourceDetailedBalance μ K ↔
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (S : SourceMarkovProcess Ω' E),
        S.initialLaw = μ → S.transition = K →
        ∀ n, sourceFiniteTrajectoryLaw S n = sourceReversedTrajectoryLaw S n := by
  constructor
  · intro h Ω' _ S hi ht
    apply (sourceMarkovProcess_reversible_iff_time_reversal S).mp
    simpa only [hi, ht] using h
  · intro h
    let S := sourceMarkovProcess_from_initial_kernel μ hμ K hK
    exact (sourceMarkovProcess_reversible_iff_time_reversal S).mpr
      (h (ℕ → E) S rfl rfl)

end ProSto.Markov
