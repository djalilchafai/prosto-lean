import ProSto.Poisson.CtmcActualMarkedPrefixLaw

/-! Packaging of only the original ch-poisson construction ingredients.
Nonexplosion is the original standing assumption of the generator section;
no jump laws, clock reconstruction or generator-path contracts are fields. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

structure SourceCtmcOriginalConstruction (Ω E : Type*) [MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] where
  chain : SourceMarkovProcess Ω E
  waits : E × ℕ → Ω → ℝ
  measurable_waits : ∀ q,Measurable (waits q)
  rate : E → ℝ
  rate_pos : ∀ x,0 < rate x
  wait_law : ∀ q,HasLaw (waits q) (expMeasure (rate q.1)) chain.measure
  independent_waits : iIndepFun waits chain.measure
  independent_chain_waits : IndepFun chain.trajectory (fun ω q => waits q ω) chain.measure
  nonexplosion : ∀ᵐ ω ∂chain.measure,
    nonExplosionTotalTime (sourceCtmcHolding (fun k ω => chain.trajectory ω k) waits) ω = ∞

namespace SourceCtmcOriginalConstruction
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def generator (C : SourceCtmcOriginalConstruction Ω E) : E → E → ℝ :=
  sourceCtmcGenerator C.rate C.chain.transition

def path (C : SourceCtmcOriginalConstruction Ω E) : Ω → ℝ≥0 → E := sourceCtmcActualPath C.chain C.waits

def marks (C : SourceCtmcOriginalConstruction Ω E) : Ω → ℕ → (E × ℝ) ⊕ Unit :=
  sourceCtmcActualMarkedPath C.chain C.waits

theorem marks_measurable (C : SourceCtmcOriginalConstruction Ω E) : Measurable C.marks :=
  sourceCtmcActualMarkedPath_measurable C.chain C.waits C.measurable_waits

end SourceCtmcOriginalConstruction
end ProSto.Poisson
