import ProSto.Markov.InverseCdfSamplerMeasurable

/-!
# Cumulative interval lengths for the inverse-CDF sampler

Source: `ch-markov.tex`, proof of `construct-cm`, lines 1084–1097. The
construction partitions `[0,1]` into consecutive cumulative-mass intervals.
This file proves the arithmetic identity that the length of the interval
assigned to a positive index `m` is `(p m).toReal`. It does not establish a
measure or pushforward identity.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Markov

/- The cumulative sums use the source endpoint convention `0,…,m`; this
recurrence is the arithmetic input for the later measure calculation. -/

theorem inverseCdfCumulativeMass_succ (p : ℕ → ℝ≥0∞) (m : ℕ) (hm : 0 < m) :
    inverseCdfCumulativeMass p m =
      inverseCdfCumulativeMass p (m - 1) + p m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one]
  unfold inverseCdfCumulativeMass
  rw [Finset.sum_range_succ]

theorem inverseCdfRealCumulativeMass_succ
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) (hm : 0 < m) :
    inverseCdfRealCumulativeMass p m =
      inverseCdfRealCumulativeMass p (m - 1) + (p m).toReal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold inverseCdfRealCumulativeMass
  rw [inverseCdfCumulativeMass_succ p (m + 1) (by omega)]
  have hfinite : inverseCdfCumulativeMass p m ≠ ∞ := by
        apply ne_of_lt
        have hle : inverseCdfCumulativeMass p m ≤ 1 := by
          unfold inverseCdfCumulativeMass
          calc
            _ ≤ ∑' k, p k := ENNReal.sum_le_tsum _
            _ = 1 := hp
        exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have htotal : inverseCdfCumulativeMass p (m + 1) ≠ ∞ := by
    apply ne_of_lt
    have hle : inverseCdfCumulativeMass p (m + 1) ≤ 1 := by
      unfold inverseCdfCumulativeMass
      calc
        _ ≤ ∑' k, p k := ENNReal.sum_le_tsum _
        _ = 1 := hp
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have hsplit := inverseCdfCumulativeMass_succ p (m + 1) (by omega)
  have hpfinite : p (m + 1) ≠ ∞ := (ENNReal.add_ne_top.mp (by
    rw [← hsplit]
    exact htotal)).2
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ⊢
  rw [ENNReal.toReal_add hfinite hpfinite]

/-- The interval assigned to a positive index has precisely its prescribed
real mass. This is the length calculation behind the uniform transport. -/
theorem inverseCdfRealCumulativeMass_intervalLength
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (m : ℕ) (hm : 0 < m) :
    inverseCdfRealCumulativeMass p m -
      inverseCdfRealCumulativeMass p (m - 1) = (p m).toReal := by
  have h := inverseCdfRealCumulativeMass_succ p hp m hm
  linarith


end ProSto.Markov
