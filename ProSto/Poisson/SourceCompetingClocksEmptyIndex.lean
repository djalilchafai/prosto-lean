import ProSto.Poisson.SourceCompetingExponentialClocks

/-! Repair for lemma `exp-compet` (ch-poisson.tex 1834–1843) and its proof
(1866–1867) in the empty-index case `E = ∅`, allowed by "E au plus
dénombrable".

* Lines 1837–1841 (law display) are *not* refuted: with the course's
  convention that a clock of rate zero never rings (line 1761), `Exp(0) = δ_∞`,
  and for `E = ∅` the infimum `V = inf ∅ = ∞` everywhere, so `Law(V) = δ_∞ =
  Exp(Σ_{z∈∅} λ_z)`; the identity `P(V = V_z) = …` is vacuous.
* Line 1866–1867 ("`P(Z ∈ E) = 1`") is false for `E = ∅`: the source's `Z` is
  `∞` (here `none`) everywhere. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

/-- `E = ∅` under the never-ringing convention (line 1761): the total rate is
`0`, the infimum is `∞` everywhere and its law is `δ_∞`, i.e. `Exp(0)` in the
course's convention; the law display of lines 1837–1841 holds. -/
theorem source_exp_compet_empty_convention {E Ω : Type*} [IsEmpty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (rates : E → ℝ) (V : E → Ω → ℝ) :
    (∑' z, rates z) = 0 ∧ (∀ ω, indexedClockMinimumENNReal V ω = ∞) ∧
    P.map (indexedClockMinimumENNReal V) = Measure.dirac ∞ := by
  have hV : indexedClockMinimumENNReal V = fun _ => ∞ := by
    funext ω; simp [indexedClockMinimumENNReal]
  refine ⟨by simp, fun ω => congrFun hV ω, ?_⟩
  rw [hV, Measure.map_const, measure_univ, one_smul]

/-- Counterexample to `P(Z ∈ E) = 1` (lines 1866–1867) for `E = ∅`: the
source's `Z` equals `∞` (`none`) everywhere, so `P(Z ∈ E) = 0`. -/
theorem source_exp_compet_empty_winner_none {E Ω : Type*} [IsEmpty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : E → Ω → ℝ) :
    (∀ ω, sourceCompetitionWinner V ω = none) ∧
    P {ω | sourceCompetitionWinner V ω ≠ none} = 0 ∧
    ¬ (∀ᵐ ω ∂P, sourceCompetitionWinner V ω ≠ none) := by
  have h : ∀ ω, sourceCompetitionWinner V ω = none := by
    intro ω
    cases hz : sourceCompetitionWinner V ω with
    | none => rfl
    | some z => exact isEmptyElim z
  have hset : {ω | sourceCompetitionWinner V ω ≠ none} = ∅ := by
    ext ω; simp [h ω]
  refine ⟨h, by rw [hset, measure_empty], fun hae => ?_⟩
  rw [ae_iff] at hae
  simp only [ne_eq, not_not, h, Set.ofPred_true, measure_univ] at hae
  exact one_ne_zero hae

end ProSto.Poisson
