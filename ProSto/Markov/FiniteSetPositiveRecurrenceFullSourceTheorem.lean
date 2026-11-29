import ProSto.Markov.FiniteSetOriginalReturnExpectation

/-! Full original `critrecpos`, ch-markov.tex:2011–2051. Only irreducibility
and finite actual first-positive-F-hit means on a finite nonempty F are
assumed. Actual stopping times, the observed finite trace chain, its finite
return expectation, and the original excursion expectation bound are derived
in source order. No trace or strong-Markov contract is an endpoint premise. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The original finite-set positive recurrence criterion, for the actual
original first-positive-return expectations at every state. -/
theorem critrecpos_full_source_theorem
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) :
    CanonicalKernelRecurrent K hK ∧ ∀ x : E,canonicalMeanReturnTime K hK x<⊤ := by
  obtain ⟨x,hx⟩ := hne
  have hxmean := canonicalMeanReturnTime_lt_top_of_finiteSet K hK hirr F hF hmean ⟨x,hx⟩
  obtain ⟨π,hπ,hπsum⟩ := (irreducible_exists_invariantProbability_iff_finite_meanReturn K hK hirr).mpr
    ⟨x,hxmean⟩
  have hh := irreducible_invariantProbability_positiveRecurrent K hK π hπ hπsum hirr
  exact ⟨hh.1,fun y => (hh.2 y).1⟩

/-- The same original criterion for the transition kernel of any primitive
source process, on its arbitrary original probability space. E^x is the
canonical law from x, uniquely determined by the primitive Markov rule. -/
theorem sourceMarkov_critrecpos_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower S.transition n x y)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit S.transition S.transition_row_sum F y<⊤) :
    CanonicalKernelRecurrent S.transition S.transition_row_sum ∧
      ∀ x : E,canonicalMeanReturnTime S.transition S.transition_row_sum x<⊤ :=
  critrecpos_full_source_theorem S.transition S.transition_row_sum hirr F hF hne hmean

end ProSto.Markov
