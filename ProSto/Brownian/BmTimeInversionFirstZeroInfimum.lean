import ProSto.Brownian.BmTimeInversionZeroAccumulation

/-!
# The infimum of positive zeros after time inversion

Source: `ch-brownien.tex:944–945`. This assembles the preceding pathwise
arbitrarily-close-zero lemma into the source's assertion that the infimum of
positive zero times is zero. The original zero set's unboundedness remains the
explicit `bmprop` interface.
-/

open scoped NNReal

namespace ProSto.Brownian

/-- The infimum of the positive zero times of the inverted path is zero,
provided the original path has an unbounded zero set. -/
theorem timeInverted_positiveZeroTimes_sInf_eq_zero
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hZerosUnbounded : ∀ R : ℝ≥0, ∃ u : ℝ≥0, R < u ∧ B u ω = 0) :
    sInf {t : ℝ≥0 | 0 < t ∧ timeInvertedPath B t ω = 0} = 0 := by
  let Z : Set ℝ≥0 := {t | 0 < t ∧ timeInvertedPath B t ω = 0}
  have hBddBelow : BddBelow Z := ⟨0, by
    intro t _
    exact bot_le⟩
  apply le_antisymm
  · by_contra hNotLe
    have hPositive : 0 < sInf Z := lt_of_not_ge hNotLe
    obtain ⟨t, ht, htSmall, hz⟩ :=
      timeInverted_zeros_arbitrarily_close (B := B) ω hZerosUnbounded
        (sInf Z) hPositive
    have hMem : t ∈ Z := ⟨ht, hz⟩
    have hInfLe : sInf Z ≤ t := csInf_le hBddBelow hMem
    exact (not_lt_of_ge hInfLe) htSmall
  · exact bot_le

end ProSto.Brownian
