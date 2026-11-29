import ProSto.Basics.CanonicalLawRealization
import ProSto.Basics.StandardBorelUniformSimulationCompanion
import ProSto.Basics.UniformSimulationArbitraryTargetBoundary

/-! ch-rappels.tex lines 48–75: the three realization problems.
1. canonical realization `(Ω,𝒜,ℙ)=(E,ℰ,μ)`, `X = id`;
2. coupling by the product space with independent canonical projections (and
   enlargement of an existing original space by an independent coordinate);
3. simulation `X = f(U)` with `U` uniform on `[0,1]`, equivalently with an
   i.i.d. sequence of symmetric Bernoulli bits.
Item 3 is a posed problem. Its asserted equivalence (uniform input ↔ fair bits)
is proved for an arbitrary measurable target; for the course's default real
targets (and all standard Borel targets) the problem is solved on any original
space carrying a uniform variable. A labelled boundary shows that on an
arbitrary measurable target the problem need not be solvable. The algorithmic
complexity minimization is not given a mathematical model by the source and is
not asserted. Everything is a thin binding of accepted modules. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Basics

/-- Item 1: canonical construction. -/
theorem source_canonical_realization {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] : HasLaw (id : E → E) μ μ :=
  rappels_canonical_law μ

/-- Item 2: canonical coupling on the product space, with independent margins,
and enlargement of an original space `(Ω,P)` carrying `X` by an independent
second coordinate of law `ν` (the law of `X` is preserved). -/
theorem source_product_coupling {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X) :
    (IsProbabilityMeasure (μ.prod ν) ∧
      HasLaw (Prod.fst : E × F → E) μ (μ.prod ν) ∧
      HasLaw (Prod.snd : E × F → F) ν (μ.prod ν) ∧
      IndepFun (Prod.fst : E × F → E) Prod.snd (μ.prod ν)) ∧
    (HasLaw (fun z : Ω × F => X z.1) (P.map X) (P.prod ν) ∧
      HasLaw (Prod.snd : Ω × F → F) ν (P.prod ν) ∧
      IndepFun (fun z : Ω × F => X z.1) Prod.snd (P.prod ν)) :=
  ⟨rappels_canonical_product_coupling μ ν, rappels_extend_original_space P ν X hX⟩

/-- Item 3, the asserted equivalence: a law is of the form `f(U)` with `U`
uniform on `[0,1]` iff it is of the form `g(B)` with `B` an i.i.d. sequence of
symmetric Bernoulli bits; arbitrary measurable target. On an original space,
uniform `U` yields i.i.d. fair bits (its binary digits, recovering `U` a.s.),
and i.i.d. fair bits yield a uniform variable. -/
theorem source_uniform_fair_bits_equivalence :
    (∀ {E : Type*} [MeasurableSpace E] (μ : Measure E),
      UniformSimulable μ ↔ FairBitSimulable μ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Ω → ℝ), Measurable U → HasLaw U uniformUnitLaw P →
      (∀ n : ℕ, HasLaw (fun ω => uniformBinaryDigits (U ω) n) fairBitLaw P) ∧
      iIndepFun (fun n ω => uniformBinaryDigits (U ω) n) P ∧
      (fun ω => fairBitsValue (uniformBinaryDigits (U ω))) =ᵐ[P] U) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → Ω → Fin 2), (∀ n, Measurable (B n)) → iIndepFun B P →
      (∀ n, HasLaw (B n) fairBitLaw P) →
      HasLaw (fun ω => fairBitsValue (fun n => B n ω)) uniformUnitLaw P) :=
  ⟨fun μ => uniform_fair_bits_closed_representation_equivalence μ,
    fun P _ U hm hU => (uniform_fair_bits_original_uniform_to_bits P U hm hU).2,
    fun P _ B hm hi hB => uniform_fair_bits_original_iid_bits_to_uniform P B hm hi hB⟩

/-- Item 3 solved for standard Borel targets (in particular the default real
targets of L95–96), on any original space carrying a uniform variable, and
equivalently from fair bits. -/
theorem source_simulation_standardBorel {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Ω) (U : Ω → ℝ) (hU : HasLaw U uniformUnitLaw P)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    UniformSimulable μ ∧ FairBitSimulable μ ∧
      ∃ f : ℝ → E, Measurable f ∧ HasLaw (f ∘ U) μ P :=
  ⟨standardBorel_uniform_simulation_companion μ, standardBorel_fair_bits_simulation_companion μ,
    standardBorel_original_uniform_simulation_companion P U hU μ⟩

/-- Labelled boundary: on an arbitrary measurable target the simulation problem
can have no solution (neither from a uniform input nor from fair bits). -/
theorem source_simulation_arbitrary_target_boundary :
    IsProbabilityMeasure ArbitraryTargetSimulationBoundary.targetLaw ∧
    ¬ UniformSimulable ArbitraryTargetSimulationBoundary.targetLaw ∧
    ¬ FairBitSimulable ArbitraryTargetSimulationBoundary.targetLaw :=
  ⟨inferInstance, ArbitraryTargetSimulationBoundary.not_uniform_simulable,
    ArbitraryTargetSimulationBoundary.not_fair_bit_simulable⟩

end ProSto.Basics
