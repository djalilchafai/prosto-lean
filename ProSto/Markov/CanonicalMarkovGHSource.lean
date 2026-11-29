import ProSto.Markov.CanonicalFirstHitLaplaceStrongMarkov
import ProSto.Markov.InfiniteVisitsTransient

/-! Full `MarkovGH` on the actual constructed chain, ch-markov.tex:721–794.
The diagonal Green formula uses the user's explicit corrected source sentence:
if ρ(x,x)<1 then G*(x,x)=ρ(x,x)/(1−ρ(x,x)). All probabilistic interfaces
are derived from stochastic K and its actual positive first-hit time. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-- All three source clauses and both return corollaries, with the corrected
diagonal formula. There are no marginal, hitting or strong-Markov contracts
among the hypotheses. -/
theorem canonical_markovGH_source_theorem
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    (∀ x y, (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet y) =
      canonicalReturnProbability K hK x y *
        (canonicalSourceLawFrom K hK y).measure (pathInfiniteVisitsSet y)) ∧
    (∀ x, canonicalReturnProbability K hK x x < 1 →
      (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet x) = 0) ∧
    (∀ y, kernelGreenPotentialStar K y y < ⊤ → ∀ x,
      kernelGreenPotentialStar K x y < ⊤ ∧
      canonicalReturnProbability K hK x y =
        kernelGreenPotentialStar K x y / (1 + kernelGreenPotentialStar K y y)) ∧
    (∀ x, canonicalReturnProbability K hK x x = 1 ↔ kernelGreenPotentialStar K x x = ⊤) ∧
    (∀ x, canonicalReturnProbability K hK x x < 1 → kernelGreenPotentialStar K x x =
      canonicalReturnProbability K hK x x / (1 - canonicalReturnProbability K hK x x)) ∧
    (∀ lam : ℝ, 0 < lam → ∀ x y,
      (∫⁻ ω, (match actualFirstReturn y ω with
        | none => 0
        | some t => ENNReal.ofReal (Real.exp (-lam * (t : ℝ))))
        ∂(canonicalSourceLawFrom K hK x).measure) =
      kernelLaplaceGreenPotentialStar K lam x y /
        (1 + kernelLaplaceGreenPotentialStar K lam y y)) := by
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let T := actualFirstReturn (E := E)
  have hMarg := canonicalSourceLawFrom_marginal K hK
  have hProb : ∀ z, IsProbabilityMeasure (P z) := fun z => (canonicalSourceLawFrom K hK z).probability
  have hFirst : IsFirstHitFamily T := actualFirstReturn_isFirstHitFamily
  have hStrong := canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK
  have hLap := canonicalSourceLawFrom_strongMarkovLaplaceAtActualFirstHit K hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simpa only [P, T, canonicalReturnProbability, mul_comm] using probability_infiniteVisits_eq_hitProbability_mul P T hFirst hStrong x y
  · intro x hx
    exact infiniteVisits_probability_eq_zero_of_returnProbability_lt_one P T hProb hFirst hStrong x hx
  · intro y hy x
    exact ⟨lt_top_iff_ne_top.mpr (kernelGreenPotentialStar_ne_top_of_diagonal_ne_top
      K P T hMarg hProb hFirst hStrong y x hy.ne),
      returnProbability_eq_greenStar_div_one_add_diagonal K P T hMarg hFirst hStrong x y hy.ne⟩
  · intro x
    constructor
    · intro hρ
      by_contra hfinite
      have hh := returnProbability_self_lt_one_of_diagonal_ne_top K P T hMarg hFirst hStrong x hfinite
      rw [show returnProbability P T x x = 1 from hρ] at hh
      exact (lt_irrefl _ hh)
    · intro htop
      by_contra hρ
      have hlt : canonicalReturnProbability K hK x x < 1 :=
        lt_of_le_of_ne (canonicalReturnProbability_le_one K hK x x) hρ
      exact (canonicalGreenStar_finite_of_returnProbability_lt_one K hK x hlt).ne htop
  · intro x hρ
    exact kernelGreenPotentialStar_eq_returnProbability_div_one_sub K P T hMarg hProb
      hFirst hStrong x (canonicalGreenStar_finite_of_returnProbability_lt_one K hK x hρ).ne hρ
  · intro lam hlam x y
    have h := firstHitLaplace_eq_greenStar_div_one_add_diagonal K hK P T hMarg hFirst hLap lam hlam x y
    rw [firstHitLaplaceTransform_eq_lintegral_match] at h
    exact h

end ProSto.Markov
