import ProSto.Markov.InvariantOccupationRepresentation

/-!
# Invariant probability and the reciprocal mean return time

Source: `ch-markov.tex:inv-irr-pos`, proof lines 1940–1950, after the recurrent
representation theorem `inv-irr`. The measure convention at 63–74 is retained.
The theorem below sums the derived representation; the desired return-time
identity is not a hypothesis. The assertion without recurrence at the very
end of the source theorem is not included in this recurrent-case module.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The expected actual positive first return for the constructed chain. -/
def canonicalMeanReturnTime (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω)
    ∂(canonicalSourceLawFrom K hK x).measure

/-- Total mass is the expected actual return time, with infinity allowed. -/
theorem canonicalMeanReturnTime_eq_tsum
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    canonicalMeanReturnTime K hK x = ∑' y, canonicalReturnOccupationWeight K hK x y := by
  exact (sourceChain_meanVisits_total (canonicalSourceLawFrom K hK x) x).symm

/-- The actual mean return time is at least one. -/
theorem one_le_canonicalMeanReturnTime
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    1 ≤ canonicalMeanReturnTime K hK x := by
  rw [canonicalMeanReturnTime_eq_tsum]
  have hx : canonicalReturnOccupationWeight K hK x x = 1 :=
    sourceChain_meanVisits_self (canonicalSourceLawFrom K hK x) x
      (canonicalSourceLawFrom_initial_self K hK x)
  rw [← hx]
  exact ENNReal.le_tsum x

/-- Summing `μ(y)=μ(x)μₓ(y)` gives the source's proportional total masses. -/
theorem invariantWeight_total_eq_mass_mul_meanReturnTime [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hfinite : ∀ y, μ y ≠ ⊤) (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) :
    (∑' y, μ y) = μ x * canonicalMeanReturnTime K hK x := by
  calc
    (∑' y, μ y) = ∑' y, μ x * canonicalReturnOccupationWeight K hK x y :=
      tsum_congr (invariantWeight_eq_scaled_canonicalReturnOccupation K hK μ hμ
        hfinite hnonzero hirr x hrec)
    _ = μ x * ∑' y, canonicalReturnOccupationWeight K hK x y := ENNReal.tsum_mul_left
    _ = μ x * canonicalMeanReturnTime K hK x := by
      rw [canonicalMeanReturnTime_eq_tsum]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A probability weight satisfies precisely the nonzero/finite-coordinate
source measure convention. -/
theorem probabilityENNWeight_finite_nonzero
    (μ : E → ℝ≥0∞) (hsum : ∑' y, μ y = 1) :
    (∀ y, μ y ≠ ⊤) ∧ ∃ z, 0 < μ z := by
  constructor
  · intro y
    have hle : μ y ≤ 1 := by rw [← hsum]; exact ENNReal.le_tsum y
    exact ne_top_of_le_ne_top (by norm_num) hle
  · by_contra h
    push Not at h
    have hzero : ∀ y, μ y = 0 := fun y => le_antisymm (h y) bot_le
    simp [hzero] at hsum

/-- Kac's source reciprocal identity, and finiteness of the mean return,
derived from invariance, total mass one and recurrence. -/
theorem invariantProbability_eq_inv_meanReturnTime [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hsum : ∑' y, μ y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) :
    canonicalMeanReturnTime K hK x < ⊤ ∧ μ x = (canonicalMeanReturnTime K hK x)⁻¹ := by
  obtain ⟨hfinite, hnonzero⟩ := probabilityENNWeight_finite_nonzero μ hsum
  have hpos := invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr x
  have hmass := invariantWeight_total_eq_mass_mul_meanReturnTime
    K hK μ hμ hfinite hnonzero hirr x hrec
  rw [hsum] at hmass
  have hDfinite : canonicalMeanReturnTime K hK x ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt hpos)] at hmass
    exact (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hmass
  have hDpos : canonicalMeanReturnTime K hK x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (one_le_canonicalMeanReturnTime K hK x))
  refine ⟨lt_top_iff_ne_top.mpr hDfinite, ?_⟩
  calc
    μ x = (μ x * canonicalMeanReturnTime K hK x) / canonicalMeanReturnTime K hK x :=
      (ENNReal.mul_div_cancel_right hDpos hDfinite).symm
    _ = 1 / canonicalMeanReturnTime K hK x := by rw [← hmass]
    _ = (canonicalMeanReturnTime K hK x)⁻¹ := one_div _

end ProSto.Markov
