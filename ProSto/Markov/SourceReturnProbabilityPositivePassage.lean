import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.SourceConditioningAtInitialState

/-! The positive hitting probability in `ch-markov.tex` lines 716–718 and
the alternative Green expressions in the source comments at 730 and 756–757. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

private theorem finitePositiveHit_iff (y : E) (p : ℕ → E) :
    actualPositiveHitTime y p < ⊤ ↔ ∃ n : ℕ, 0 < n ∧ p n = y := by
  rw [← actualFirstReturn_isSome_iff]
  cases ht : actualFirstReturn y p <;> simp [actualPositiveHitTime, ht]

variable [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [DecidableEq E]

omit [DecidableEq E] in
/-- The return/hitting probability of every point-start kernel equals the
probability that the extended, strictly positive first hitting time is finite. -/
theorem returnProbability_finitePositivePassage (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x y : E) :
    canonicalReturnProbability K hK x y =
      (canonicalSourceLawFrom K hK x).measure {p | actualPositiveHitTime y p < ⊤} := by
  change (canonicalSourceLawFrom K hK x).measure (firstHitAtYEvent (actualFirstReturn y) y) = _
  rw [actualFirstHitEvent_eq_positiveVisit]
  congr 1
  ext p
  exact (finitePositiveHit_iff y p).symm

/-- The two commented forms written directly in the chapter's kernel
notation. Only the quotient requires finiteness of the diagonal. -/
theorem returnProbability_green_product_quotient (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x y : E) :
    kernelGreenPotentialStar K x y = kernelGreenPotential K y y * canonicalReturnProbability K hK x y ∧
    (kernelGreenPotentialStar K y y < ⊤ →
      canonicalReturnProbability K hK x y = kernelGreenPotentialStar K x y / kernelGreenPotential K y y) := by
  constructor
  · exact kernelGreenPotentialStar_eq_kernelGreenPotential_mul_hitProbability K
      (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn
      (canonicalSourceLawFrom_marginal K hK) actualFirstReturn_isFirstHitFamily
      (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) x y
  · intro hy
    rw [kernelGreenPotential_diag_eq_one_add_star]
    exact ((canonical_markovGH_source_theorem K hK).2.2.1 y hy x).2

variable [MeasurableSpace Ω]

/-- On any realization started at x, the event in the definition of ρ is
evaluated on its own probability space. -/
theorem source_returnProbability_finitePositivePassage (S : SourceMarkovProcess Ω E) (x y : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0) :
    canonicalReturnProbability S.transition S.transition_row_sum x y =
      S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
  rw [← sourceMarkov_positiveHit_probability S _ _ x hν rfl y]
  unfold sourceMarkovPositiveHitProbability
  congr 1
  ext ω
  exact (finitePositiveHit_iff y (S.trajectory ω)).symm

/-- With positive initial mass at x, ordinary conditioning on the original
initial-state event gives the same hitting probability. -/
theorem conditional_returnProbability_finitePositivePassage (S : SourceMarkovProcess Ω E)
    (x y : E) (hx : 0 < S.initialLaw x) :
    canonicalReturnProbability S.transition S.transition_row_sum x y =
      sourceInitialCondition S x {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤} := by
  obtain ⟨R, hμ, hX, hK, hν, _⟩ := source_initial_condition_gives_point_start S x hx
  have h := source_returnProbability_finitePositivePassage R x y hν
  simpa only [hK, hμ, hX] using h

/-- The product form remains valid on every point-start realization even
when the diagonal Green potential is infinite. The quotient form uses
finite positive-time diagonal potential, as in the surrounding source item. -/
theorem source_returnProbability_green_product_quotient (S : SourceMarkovProcess Ω E)
    (x y : E) (hν : S.initialLaw = fun z => if z = x then 1 else 0) :
    let K := S.transition
    let p := S.measure {ω | actualPositiveHitTime y (S.trajectory ω) < ⊤}
    kernelGreenPotentialStar K x y = kernelGreenPotential K y y * p ∧
    (kernelGreenPotentialStar K y y < ⊤ → p = kernelGreenPotentialStar K x y / kernelGreenPotential K y y) := by
  dsimp only
  rw [← source_returnProbability_finitePositivePassage S x y hν]
  exact returnProbability_green_product_quotient S.transition S.transition_row_sum x y

end ProSto.Markov
