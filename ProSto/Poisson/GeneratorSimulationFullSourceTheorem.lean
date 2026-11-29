import ProSto.Poisson.CtmcGeneratorWholePathLaw

/-! Full literal active carac-L (ch-poisson.tex1614–1636, proof1690–1740).
The original ingredients are packaged by SourceCtmcOriginalConstruction:
primitive Markov chain, independent state/global-step exponential array,
strictly positive rates, and the section's standing nonexplosion assumption.
Every continuous jump time is the printed strict-future infimum. All finite
and infinite branches, joint row laws, and actual whole-path Q uniqueness
are derived through the original U_n and actual clock sums. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- All active clauses of the original generator simulation theorem.
The conditional clauses have the ordinary positive-conditioning-mass
convention; the consumed raw identities also cover null fibers. The final
comparison permits different original sample spaces and fixes initial law. -/
theorem carac_L_full_source_theorem (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ᵐ ω ∂C.chain.measure,
      Monotone (fun n => sourceCtmcActualJumpTime C.chain C.waits n ω) ∧
      Tendsto (fun n => sourceCtmcActualJumpTime C.chain C.waits n ω) atTop
        (𝓝 (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits) ω))) ∧
    (∀ (n : ℕ) (x : E),C.chain.measure (sourceCtmcActualJumpEndpointEvent C.chain C.waits n x) ≠ 0 →
      (C.generator x x = 0 →
        ∀ᵐ ω ∂sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x,
          sourceCtmcActualJumpTime C.chain C.waits (n+1) ω = ∞) ∧
      (C.generator x x ≠ 0 →
        IsProbabilityMeasure (sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x) ∧
        (∀ᵐ ω ∂sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x,
          sourceCtmcActualJumpTime C.chain C.waits (n+1) ω ≠ ∞) ∧
        IndepFun (sourceCtmcActualHoldingDuration C.chain C.waits n)
          (sourceCtmcActualNextJumpState C.chain C.waits n)
          (sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x) ∧
        HasLaw (sourceCtmcActualHoldingDuration C.chain C.waits n) (expMeasure (-C.generator x x))
          (sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x) ∧
        (∀ y : E,y ≠ x → (sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x)
          {ω | sourceCtmcActualNextJumpState C.chain C.waits n ω = y} =
            ENNReal.ofReal (-C.generator x y / C.generator x x)))) ∧
    (∀ D : SourceCtmcOriginalConstruction Ω' E,C.chain.initialLaw = D.chain.initialLaw → C.generator = D.generator →
      C.chain.measure.map C.path = D.chain.measure.map D.path) := by
  refine ⟨carac_L_actual_jump_times_part_one C.chain C.waits C.rate C.rate_pos C.wait_law C.nonexplosion,?_,?_⟩
  · intro n x hp
    exact ⟨fun hx => sourceCtmc_actual_absorbing_jump C.chain C.waits C.rate C.rate_pos C.wait_law C.nonexplosion n x hx hp,
      fun hx => carac_L_actual_nonabsorbing_rows C.chain C.waits C.measurable_waits C.rate C.rate_pos C.wait_law
        C.independent_waits C.independent_chain_waits C.nonexplosion n x hx hp⟩
  · intro D hν hQ
    exact carac_L_whole_path_law_only_generator C D hν hQ

end ProSto.Poisson
