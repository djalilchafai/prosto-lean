import ProSto.Markov.InvariantProbabilityNormalization

/-!
# Positive and null recurrence are class properties

Source: `ch-markov.tex:inv-irr-pos`, lines 1940–1945. The course applies the
proportionality theorem to the actual occupation measures and then to their
total masses. These identities are derived here from the actual stochastic
kernel and its recurrent path laws, rather than postulated return identities.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Under recurrence the actual occupation is a source invariant measure:
it is invariant, finite on singletons and nonzero. -/
theorem recurrentOccupation_sourceInvariantMeasure [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) :
    InvariantENNWeight K (canonicalReturnOccupationWeight K hK x) ∧
      (∀ y, canonicalReturnOccupationWeight K hK x y ≠ ⊤) ∧
      ∃ z, 0 < canonicalReturnOccupationWeight K hK x z := by
  let L := canonicalSourceLawFrom K hK x
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hK x
  refine ⟨sourceChain_meanVisits_invariant_of_recurrent L x hx hrec, ?_, ?_⟩
  · intro y
    exact ne_of_lt (sourceChain_meanVisits_pos_finite L x hx hirr y).2
  · exact ⟨x, (sourceChain_meanVisits_pos_finite L x hx hirr x).1⟩

/-- The source's proportionality identity for the total masses of the two
actual return occupation measures. -/
theorem canonicalMeanReturnTime_proportional [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E)
    (hxrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x)
    (hyrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = y) :
    canonicalMeanReturnTime K hK x = canonicalReturnOccupationWeight K hK x y *
      canonicalMeanReturnTime K hK y := by
  obtain ⟨hR, hfinite, hnonzero⟩ := recurrentOccupation_sourceInvariantMeasure K hK hirr x hxrec
  rw [canonicalMeanReturnTime_eq_tsum K hK x]
  exact invariantWeight_total_eq_mass_mul_meanReturnTime K hK
    (canonicalReturnOccupationWeight K hK x) hR hfinite hnonzero hirr y hyrec

/-- Positive recurrence is a class property in the irreducible recurrent
case, as stated in `inv-irr-pos`. -/
theorem canonicalMeanReturnTime_lt_top_iff [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E)
    (hxrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x)
    (hyrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = y) :
    canonicalMeanReturnTime K hK x < ⊤ ↔ canonicalMeanReturnTime K hK y < ⊤ := by
  have hscale := canonicalMeanReturnTime_proportional K hK hirr x y hxrec hyrec
  have hR := sourceChain_meanVisits_pos_finite (canonicalSourceLawFrom K hK x) x
    (canonicalSourceLawFrom_initial_self K hK x) hirr y
  change 0 < canonicalReturnOccupationWeight K hK x y ∧
    canonicalReturnOccupationWeight K hK x y < ⊤ at hR
  constructor
  · intro hfinite
    apply lt_top_iff_ne_top.mpr
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt hR.1)] at hscale
    exact (ne_of_lt hfinite) hscale
  · intro hfinite
    rw [hscale]
    exact ENNReal.mul_lt_top hR.2 hfinite

/-- Null recurrence is likewise a class property. -/
theorem canonicalMeanReturnTime_eq_top_iff [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E)
    (hxrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x)
    (hyrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = y) :
    canonicalMeanReturnTime K hK x = ⊤ ↔ canonicalMeanReturnTime K hK y = ⊤ := by
  have h := canonicalMeanReturnTime_lt_top_iff K hK hirr x y hxrec hyrec
  simpa only [lt_top_iff_ne_top, not_iff_not, not_not] using not_congr h

/-- Finite state space forces finite total occupation, under the source
irreducibility hypothesis. -/
theorem canonicalMeanReturnTime_lt_top_of_finite [DecidableEq E] [Finite E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E) : canonicalMeanReturnTime K hK x < ⊤ := by
  let := Fintype.ofFinite E
  rw [canonicalMeanReturnTime_eq_tsum, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro y _
  exact (sourceChain_meanVisits_pos_finite (canonicalSourceLawFrom K hK x) x
    (canonicalSourceLawFrom_initial_self K hK x) hirr y).2

/-- The reciprocal excursion identity stated at the end of the recurrent
branch of `inv-irr`. -/
theorem canonicalReturnOccupation_reciprocal [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E)
    (hxrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x)
    (hyrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = y) :
    canonicalReturnOccupationWeight K hK x y * canonicalReturnOccupationWeight K hK y x = 1 := by
  obtain ⟨hR, hfinite, hnonzero⟩ := recurrentOccupation_sourceInvariantMeasure K hK hirr x hxrec
  have h := invariantWeight_eq_scaled_canonicalReturnOccupation K hK
    (canonicalReturnOccupationWeight K hK x) hR hfinite hnonzero hirr y hyrec x
  have hself : canonicalReturnOccupationWeight K hK x x = 1 :=
    sourceChain_meanVisits_self (canonicalSourceLawFrom K hK x) x
      (canonicalSourceLawFrom_initial_self K hK x)
  exact h.symm.trans hself

end ProSto.Markov
