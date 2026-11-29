import ProSto.Markov.FiniteSourceInvariantCone
import ProSto.Markov.FiniteSourcePositiveRecurrence

/-! Full original `rec-fini`, ch-markov.tex:3462–3524. The original source
process supplies nonemptiness and arbitrary-Ω capture. Actual recurrent
quotient classes carry unique invariant laws, and all source invariant
measures are exactly their nonnegative nonzero real combinations. -/
open MeasureTheory Set Classical
open scoped ENNReal
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E] [Finite E]

/-- Literal full finite-state theorem, without ambient irreducibility or an
inhabited-state input. The finite list of classes is the actual quotient. -/
theorem rec_fini_full_source_theorem (S : SourceMarkovProcess Ω E) :
    let K := S.transition
    let hK := S.transition_row_sum
    ((∃ y,sourceStateRecurrent K hK y) ∧
      (∀ y,sourceStateRecurrent K hK y → canonicalMeanReturnTime K hK y<⊤) ∧
      (∀ᵐ ω ∂S.measure,sourcePathFirstHit {y | sourceStateRecurrent K hK y} (S.trajectory ω)<⊤) ∧
      ((∀ u v : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n u v) →
        CanonicalKernelRecurrent K hK ∧ ∀ y,canonicalMeanReturnTime K hK y<⊤)) ∧
    ((∃ r : ℕ,0<r ∧ Nonempty (sourceRecurrentClassIndex K hK ≃ Fin r)) ∧
      (∀ q : sourceRecurrentClassIndex K hK,
        InvariantENNWeight K (sourceRecurrentClassLaw K hK q) ∧
          (∑' y,sourceRecurrentClassLaw K hK q y)=1 ∧
          ∀ y,y∉sourceRecurrentClassSet K hK q → sourceRecurrentClassLaw K hK q y=0) ∧
      (∀ (q : sourceRecurrentClassIndex K hK) (y : E),
        0<sourceRecurrentClassLaw K hK q y ↔ y∈sourceRecurrentClassSet K hK q) ∧
      (∀ (q : sourceRecurrentClassIndex K hK) (μ : E → ℝ≥0∞),
        InvariantENNWeight K μ → (∑' y,μ y)=1 →
        (∀ y,y∉sourceRecurrentClassSet K hK q → μ y=0) → μ=sourceRecurrentClassLaw K hK q) ∧
      (∀ μ : E → ℝ≥0∞,
        (InvariantENNWeight K μ ∧ (∀ y,μ y≠⊤) ∧ (∃ y,0<μ y)) ↔
        ∃ a : sourceRecurrentClassIndex K hK → ℝ,
          (∀ q,0≤a q) ∧ (∃ q,0<a q) ∧ μ=sourceRecurrentClassCombination K hK a) ∧
      ∀ a : sourceRecurrentClassIndex K hK → ℝ,(∀ q,0≤a q) →
        ((∑' y,sourceRecurrentClassCombination K hK a y)=1 ↔ (∑' q,a q)=1)) := by
  obtain ⟨x,hx⟩ := finite_source_recurrent_nonempty S
  have hne : Nonempty (sourceRecurrentClassIndex S.transition S.transition_row_sum) :=
    ⟨sourceRecurrentClassIndexOfState _ _ x hx⟩
  letI := hne
  letI := Fintype.ofFinite (sourceRecurrentClassIndex S.transition S.transition_row_sum)
  refine ⟨⟨⟨x,hx⟩,finite_source_recurrent_meanReturn_lt_top _ _,
    finite_source_first_recurrent_hit_ae S,?_⟩,
    ⟨?_,sourceRecurrentClassLaw_properties _ _,sourceRecurrentClassLaw_pos_iff _ _,
      sourceRecurrentClassLaw_unique _ _,?_,sourceRecurrentClassCombination_probability_iff _ _⟩⟩
  · intro hirr
    exact ⟨(finite_irreducible_positiveRecurrent _ _ hirr x).1,
      (finite_irreducible_positiveRecurrent _ _ hirr x).2.1⟩
  · exact ⟨Fintype.card _,Fintype.card_pos,⟨Fintype.equivFin _⟩⟩
  · intro μ
    constructor
    · rintro ⟨hμ,hf,hn⟩
      exact finite_source_invariant_real_coefficients _ _ μ hμ hf hn
    · rintro ⟨a,ha,hn,rfl⟩
      exact sourceRecurrentClassCombination_source_measure _ _ a ha hn

/-- Each canonical class weight is an actual probability measure, supported
by its actual quotient class, with the same singleton invariant equations. -/
def sourceRecurrentClassMeasure (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) : Measure E :=
  Measure.sum (fun y => sourceRecurrentClassLaw K hK q y • Measure.dirac y)

theorem sourceRecurrentClassMeasure_probability (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) :
    IsProbabilityMeasure (sourceRecurrentClassMeasure K hK q) := by
  constructor
  simpa [sourceRecurrentClassMeasure,Measure.sum_apply,Measure.smul_apply] using
    (sourceRecurrentClassLaw_properties K hK q).2.1

theorem sourceRecurrentClassMeasure_support (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (q : sourceRecurrentClassIndex K hK) :
    sourceRecurrentClassMeasure K hK q (sourceRecurrentClassSet K hK q)ᶜ=0 := by
  rw [sourceRecurrentClassMeasure,Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply ENNReal.tsum_eq_zero.mpr
  intro y
  by_cases hy : y∈sourceRecurrentClassSet K hK q
  · simp [Measure.smul_apply,Measure.dirac_apply,hy]
  · simp [(sourceRecurrentClassLaw_properties K hK q).2.2 y hy]

end ProSto.Markov
