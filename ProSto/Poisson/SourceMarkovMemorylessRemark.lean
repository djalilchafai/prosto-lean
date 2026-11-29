import ProSto.Markov.SourceWeakMarkovComplete
import ProSto.Markov.SourceDiscreteJumpJointLaw
import ProSto.Markov.SourceDiscreteJumpSimulation

/-!
# Markov chains: conditionally independent geometric holding times and weak Markov

Source: `ch-poisson.tex`, remark lines 131–145 ("Processus de Markov : indépendance et
amnésie"). Thin bindings to accepted `ProSto.Markov` results, for an arbitrary
`CM(E, P, ν)` on an arbitrary sample space:
* the holding durations are conditionally independent and geometric with state-dependent
  parameters: every prescribed run history (states `x_0, …, x_r`, self-step counts
  `m_0, …, m_{r-1}`) has probability `ν(x_0) ∏ P(x_j,x_j)^{m_j} P(x_j,x_{j+1})` (a product of
  geometric and destination factors), and given the `n`-th jump epoch at `x`, the next holding
  time is `m` and the next state `y ≠ x` with probability `P(x,x)^{m-1} P(x,y)`;
* the weak Markov property: conditionally on `{X_k = x}`, `(X_{n+k})_n` is a `CM(E,P,δ_x)`
  independent of `F_k = σ(X_0,…,X_k)`.
The heuristic last sentence of the remark ("cela suggère de concevoir…") is not a statement.
-/

open MeasureTheory ProbabilityTheory ProSto.Markov
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Remark lines 131–137: holding durations of a `CM(E,P,ν)` are conditionally independent
and geometric (parameters depending on the visited states). -/
theorem source_markov_chain_geometric_holding_times (S : SourceMarkovProcess Ω E) :
    (∀ (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ), (∀ j < r, x (j + 1) ≠ x j) →
      S.measure (S.trajectory ⁻¹' ProSto.Poisson.sourceCtmcRunAtom x m r) =
        S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
          S.transition (x j) (x j) ^ m j * S.transition (x j) (x (j + 1))) ∧
    (∀ (n m : ℕ) (x y : E), 0 < m → x ≠ y →
      S.measure (finiteStoppingEndpoint S (fun ω => discretePathJumpTime (S.trajectory ω) n) x)
        ≠ 0 →
      S.measure[discreteHoldingDestinationEvent S.trajectory n m y |
          finiteStoppingEndpoint S (fun ω => discretePathJumpTime (S.trajectory ω) n) x] =
        S.transition x x ^ (m - 1) * S.transition x y) := by
  refine ⟨fun x m r hx => ?_, fun n m x y hm hxy hp => ?_⟩
  · rw [discrete_jump_simulation_run_history S x m r hx]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    unfold discreteCompletedRunMass
    have hy : x (j + 1) ≠ x j := hx j (Finset.mem_range.mp hj)
    split_ifs with hlt
    · simpa only [ite_eq_right hy] using
        sourceCtmc_geometric_exit_atom_factor S.transition S.transition_row_sum (x j) hlt (m j)
          (x (j + 1))
    · have hdiag : S.transition (x j) (x j) = 1 :=
        le_antisymm (S.transition_row_sum (x j) ▸ ENNReal.le_tsum (x j)) (le_of_not_gt hlt)
      have hzero := (closedSet_iff_no_exit_edge S.transition S.transition_row_sum {x j}).mp
        ((absorbingState_iff_diagonal_one S.transition S.transition_row_sum (x j)).2 hdiag)
        (x j) (Set.mem_singleton _) (x (j + 1)) hy
      simp [hzero]
  · have h := discrete_jump_joint_conditional_law S n m hm x y hxy hp
    exact h.1.trans h.2

omit [DecidableEq E] in
/-- Remark lines 137–142: weak Markov property of an arbitrary `CM(E,P,ν)`: for `k ∈ ℕ`,
`x ∈ E` with `P(X_k = x) > 0`, under `P(· ∣ X_k = x)` the shifted process `(X_{n+k})_n`
is a `CM(E,P,δ_x)` (its law is the canonical chain from `x`) and is independent of `F_k`. -/
theorem source_markov_chain_weak_markov (S : SourceMarkovProcess Ω E) (k : ℕ) (x : E)
    (hpos : S.measure {ω | S.trajectory ω k = x} ≠ 0) :
    IsProbabilityMeasure (sourceMarkovStateConditionedMeasure S k x) ∧
    (∃ R : SourceMarkovProcess Ω E,
      R.measure = sourceMarkovStateConditionedMeasure S k x ∧
      R.trajectory = sourceMarkovTimeShift S k ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    Measure.map (sourceMarkovTimeShift S k) (sourceMarkovStateConditionedMeasure S k x) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ∧
    Indep (MeasurableSpace.comap (sourceMarkovTimeShift S k) MeasurableSpace.pi)
      (sourceMarkovProcessFiltration S k) (sourceMarkovStateConditionedMeasure S k x) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := sourceMarkov_weakMarkov S k x hpos
  exact ⟨h1, h2, h3, h4⟩

end ProSto.Poisson
