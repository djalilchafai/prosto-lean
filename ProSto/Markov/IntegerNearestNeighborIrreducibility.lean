import ProSto.Markov.KernelPowerGreenCommunication

/-!
# Positive nearest-neighbor paths on the integer line

Source: `ch-markov.tex:mesloisinv`, biased walk on ℤ. Positive probabilities
in both directions give the source irreducibility criterion by explicit
finite paths, with a two-step return used when the endpoints coincide.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem integer_power_up (K : ℤ → ℤ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1)) (x : ℤ) (n : ℕ) :
    0 < countableKernelPower K n x (x + n) := by
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change 0 < ∑' z, countableKernelPower K n x z * K z (x + (n + 1 : ℕ))
    have hnext : 0 < K (x + n) (x + (n + 1 : ℕ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hup (x + n)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt ih) (ne_of_gt hnext))
      (ENNReal.le_tsum (f := fun z => countableKernelPower K n x z * K z (x + (n + 1 : ℕ)))
        (x + n))

private theorem integer_power_down (K : ℤ → ℤ → ℝ≥0∞)
    (hdown : ∀ x, 0 < K x (x - 1)) (x : ℤ) (n : ℕ) :
    0 < countableKernelPower K n x (x - n) := by
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change 0 < ∑' z, countableKernelPower K n x z * K z (x - (n + 1 : ℕ))
    have hnext : 0 < K (x - n) (x - (n + 1 : ℕ)) := by
      have heq : x - (n + 1 : ℕ) = (x - n) - 1 := by omega
      rw [heq]
      exact hdown (x - n)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt ih) (ne_of_gt hnext))
      (ENNReal.le_tsum (f := fun z => countableKernelPower K n x z * K z (x - (n + 1 : ℕ)))
        (x - n))

/-- Every integer nearest-neighbor kernel with positive probabilities in
both directions is irreducible in the source positive-length convention. -/
theorem integerNearestNeighbor_irreducible (K : ℤ → ℤ → ℝ≥0∞)
    (hup : ∀ x, 0 < K x (x + 1)) (hdown : ∀ x, 0 < K x (x - 1)) :
    ∀ x y : ℤ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y := by
  intro x y
  by_cases hxy : x < y
  · have hn : ((y - x).toNat : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
    refine ⟨(y - x).toNat, by omega, ?_⟩
    have htarget : x + ((y - x).toNat : ℤ) = y := by omega
    simpa only [htarget] using integer_power_up K hup x (y - x).toNat
  · by_cases hyx : y < x
    · have hn : ((x - y).toNat : ℤ) = x - y := Int.toNat_of_nonneg (by omega)
      refine ⟨(x - y).toNat, by omega, ?_⟩
      have htarget : x - ((x - y).toNat : ℤ) = y := by omega
      simpa only [htarget] using integer_power_down K hdown x (x - y).toNat
    · have heq : x = y := by omega
      subst y
      refine ⟨2, by omega, ?_⟩
      change 0 < ∑' z, countableKernelPower K 1 x z * K z x
      have hfirst := integer_power_up K hup x 1
      have hlast : 0 < K (x + 1) x := by simpa using hdown (x + 1)
      exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt hfirst) (ne_of_gt hlast))
        (ENNReal.le_tsum (f := fun z => countableKernelPower K 1 x z * K z x) (x + 1))

end ProSto.Markov
