import ProSto.Markov.CanonicalMarkovGHSource
import ProSto.Markov.SourceMarkovProcessCharacterization

/-! Original-space transport of the corrected `MarkovGH` statement,
`ch-markov.tex:720–745`. A primitive source chain started at x retains its
actual sample space, positive-hit event, infinite-visit event and first-hit
Laplace integral. Equality with the canonical trajectory law is derived
from the primitive source conditional rule, never a caller contract. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem sourceMarkov_pointStart_pathLaw (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (htransition : S.transition = K) :
    S.measure.map S.trajectory = (canonicalSourceLawFrom K hK x).measure := by
  have hp := sourceMarkovProcess_map_eq_canonical S x
  convert! hp using 1 <;> simp [canonicalSourceLawFrom, canonicalSourceLaw, hν, htransition]
  congr 1
  funext z
  by_cases hz : z = x <;> simp [hz]

def sourceMarkovPositiveHitProbability (S : SourceMarkovProcess Ω E) (y : E) : ℝ≥0∞ :=
  S.measure {ω | ∃ n : ℕ, 0 < n ∧ S.trajectory ω n = y}

theorem sourceMarkov_positiveHit_probability (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (htransition : S.transition = K) (y : E) :
    sourceMarkovPositiveHitProbability S y = canonicalReturnProbability K hK x y := by
  have hs : MeasurableSet {p : ℕ → E | ∃ n : ℕ, 0 < n ∧ p n = y} := by
    have he : {p : ℕ → E | ∃ n : ℕ, 0 < n ∧ p n = y} =
        ⋃ n : ℕ, ⋃ (_ : 0 < n), {p : ℕ → E | p n = y} := by ext p; simp
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (measurableSet_singleton y).preimage (measurable_pi_apply n)
  have hm := congrArg (fun μ : Measure (ℕ → E) => μ {p | ∃ n : ℕ, 0 < n ∧ p n = y})
    (sourceMarkov_pointStart_pathLaw S K hK x hν htransition)
  rw [Measure.map_apply S.measurable_trajectory hs] at hm
  change sourceMarkovPositiveHitProbability S y = _ at hm
  rw [hm]
  change _ = (canonicalSourceLawFrom K hK x).measure (firstHitAtYEvent (actualFirstReturn y) y)
  rw [actualFirstHitEvent_eq_positiveVisit]

theorem sourceMarkov_infiniteVisits_probability (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (htransition : S.transition = K) (y : E) :
    S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y) =
      (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet y) := by
  rw [← Measure.map_apply S.measurable_trajectory (pathInfiniteVisitsSet_measurable y),
    sourceMarkov_pointStart_pathLaw S K hK x hν htransition]

theorem sourceMarkov_actualFirstHit_laplace (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (htransition : S.transition = K) (lam : ℝ) (hlam : 0 < lam) (y : E) :
    (∫⁻ ω, (match actualFirstReturn y (S.trajectory ω) with
      | none => 0
      | some t => ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))) ∂S.measure) =
      kernelLaplaceGreenPotentialStar K lam x y /
        (1 + kernelLaplaceGreenPotentialStar K lam y y) := by
  have hm := firstHitLaplaceWeight_measurable actualFirstReturn
    actualFirstReturn_isFirstHitFamily y lam
  have hi := lintegral_map (μ := S.measure) hm S.measurable_trajectory
  rw [sourceMarkov_pointStart_pathLaw S K hK x hν htransition] at hi
  have he := (canonical_markovGH_source_theorem K hK).2.2.2.2.2 lam hlam x y
  have hc (p : ℕ → E) : firstHitLaplaceWeight (actualFirstReturn y) lam p =
      (match actualFirstReturn y p with
        | none => 0
        | some t => ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))) :=
    firstHitLaplaceWeight_eq_match (actualFirstReturn y) lam p
  simp only [hc] at hi
  exact hi.symm.trans he

theorem sourceMarkov_markovGH_original_space (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hν : S.initialLaw = fun z => if z = x then 1 else 0)
    (htransition : S.transition = K) :
    (∀ y, S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y) =
      sourceMarkovPositiveHitProbability S y *
        (canonicalSourceLawFrom K hK y).measure (pathInfiniteVisitsSet y)) ∧
    (sourceMarkovPositiveHitProbability S x < 1 →
      S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet x) = 0) ∧
    (∀ y, kernelGreenPotentialStar K y y < ⊤ →
      kernelGreenPotentialStar K x y < ⊤ ∧
      sourceMarkovPositiveHitProbability S y =
        kernelGreenPotentialStar K x y / (1 + kernelGreenPotentialStar K y y)) ∧
    (sourceMarkovPositiveHitProbability S x = 1 ↔ kernelGreenPotentialStar K x x = ⊤) ∧
    (sourceMarkovPositiveHitProbability S x < 1 → kernelGreenPotentialStar K x x =
      sourceMarkovPositiveHitProbability S x / (1-sourceMarkovPositiveHitProbability S x)) ∧
    (∀ lam : ℝ, 0 < lam → ∀ y,
      (∫⁻ ω, (match actualFirstReturn y (S.trajectory ω) with
        | none => 0
        | some t => ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))) ∂S.measure) =
        kernelLaplaceGreenPotentialStar K lam x y /
          (1 + kernelLaplaceGreenPotentialStar K lam y y)) := by
  have h := canonical_markovGH_source_theorem K hK
  simp_rw [sourceMarkov_positiveHit_probability S K hK x hν htransition,
    sourceMarkov_infiniteVisits_probability S K hK x hν htransition]
  exact ⟨h.1 x, h.2.1 x, fun y hy => h.2.2.1 y hy x, h.2.2.2.1 x,
    h.2.2.2.2.1 x, sourceMarkov_actualFirstHit_laplace S K hK x hν htransition⟩

end ProSto.Markov
