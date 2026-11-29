import ProSto.Brownian.LevyDyadicUniformSeries

/-! Deterministic interval identities for the Gaussian Haar series on the
unit interval. Wavelets from distinct cells are orthogonal in the actual
Lebesgue L² space. -/

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
noncomputable section

namespace ProSto.Brownian

def levyDyadicPoint (j k : ℕ) : ℝ := k / (2 : ℝ)^j

def levyDyadicCell (j k : ℕ) : ActualBrownianHilbert :=
  brownianIntervalVector (levyDyadicPoint j k) (levyDyadicPoint j (k+1))

theorem levyDyadicPoint_nonneg (j k : ℕ) : 0 ≤ levyDyadicPoint j k := by
  unfold levyDyadicPoint
  positivity

theorem levyDyadicPoint_mono (j : ℕ) : Monotone (levyDyadicPoint j) := by
  intro k l h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem levyDyadicPoint_even (j k : ℕ) : levyDyadicPoint (j+1) (2*k) = levyDyadicPoint j k := by
  simp only [levyDyadicPoint, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem levyDyadicPoint_mid (j k : ℕ) :
    levyDyadicPoint (j+1) (2*k+1) = levyDyadicPoint j k + 1/(2*(2 : ℝ)^j) := by
  simp only [levyDyadicPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  field_simp

theorem levyHaarWavelet_cells (j k : ℕ) :
    levyHaarWavelet j k = (Real.sqrt 2)^j •
      (levyDyadicCell (j+1) (2*k) - levyDyadicCell (j+1) (2*k+1)) := by
  have hend : levyDyadicPoint j (k+1) =
      levyDyadicPoint j k + 1/(2*(2 : ℝ)^j) + 1/(2*(2 : ℝ)^j) := by
    simp only [levyDyadicPoint,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [levyDyadicCell,levyDyadicCell,show 2*k+1+1=2*(k+1) by omega,
    levyDyadicPoint_even,levyDyadicPoint_even,levyDyadicPoint_mid,hend]
  rfl

theorem levyDyadicCell_split (j k : ℕ) :
    levyDyadicCell (j+1) (2*k) + levyDyadicCell (j+1) (2*k+1) = levyDyadicCell j k := by
  unfold levyDyadicCell
  rw [brownianIntervalVector_add (levyDyadicPoint_mono _ (Nat.le_succ _))
    (levyDyadicPoint_mono _ (Nat.le_succ _)),
    show (2*k).succ.succ=2*(k+1) by omega,levyDyadicPoint_even,levyDyadicPoint_even]

theorem levyDyadicTent_grid_zero (j k l m : ℕ) (hl : l ≤ j) :
    levyDyadicTent j k (levyDyadicPoint l m) = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hz : (2:ℝ)^(l+r)*levyDyadicPoint l m = ((2^r*m : ℕ) : ℝ) := by
    simp only [levyDyadicPoint,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [levyDyadicTent,hz]
  apply max_eq_left
  rcases le_or_gt (2^r*m) k with h|h
  · have hR : ((2^r*m : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hR : (k:ℝ)+1 ≤ ((2^r*m : ℕ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem levyDyadicTent_mid (j k m : ℕ) :
    levyDyadicTent j k (levyDyadicPoint (j+1) (2*m+1)) = if k=m then 1 else 0 := by
  have hz : (2:ℝ)^j*levyDyadicPoint (j+1) (2*m+1) = (m:ℝ)+1/2 := by
    simp only [levyDyadicPoint,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    field_simp
  rw [levyDyadicTent,hz]
  by_cases h : k=m
  · subst m
    simp
  · rw [ite_eq_right h]
    apply max_eq_left
    rcases lt_or_gt_of_ne h with h|h
    · have hR : (k:ℝ)+1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hR : (m:ℝ)+1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith

theorem levyDyadicCell_inner_wavelet (l m j k : ℕ) :
    inner ℝ (levyDyadicCell l m) (levyHaarWavelet j k) =
      (1/(2*(Real.sqrt 2)^j)) * (levyDyadicTent j k (levyDyadicPoint l (m+1)) -
        levyDyadicTent j k (levyDyadicPoint l m)) := by
  have h := brownianIntervalVector_add (levyDyadicPoint_nonneg l m)
    (levyDyadicPoint_mono l (Nat.le_succ m))
  have he : levyDyadicCell l m = brownianIntervalVector 0 (levyDyadicPoint l (m+1)) -
      brownianIntervalVector 0 (levyDyadicPoint l m) := by
    rw [← h]
    simp [levyDyadicCell]
  rw [he,inner_sub_left,levy_haar_indicator_coefficient,levy_haar_indicator_coefficient,mul_sub]

theorem levyHaarWavelet_inner_finer (l m j k : ℕ) (hlj : l < j) :
    inner ℝ (levyHaarWavelet l m) (levyHaarWavelet j k) = 0 := by
  rw [levyHaarWavelet_cells l m,real_inner_smul_left,inner_sub_left]
  simp only [levyDyadicCell_inner_wavelet,levyDyadicTent_grid_zero _ _ _ _ hlj,
    sub_self,mul_zero]

theorem levyHaarWavelet_inner_same_level (j m k : ℕ) (hmk : m ≠ k) :
    inner ℝ (levyHaarWavelet j m) (levyHaarWavelet j k) = 0 := by
  rw [levyHaarWavelet_cells j m,real_inner_smul_left,inner_sub_left]
  simp only [levyDyadicCell_inner_wavelet,show 2*m+1+1=2*(m+1) by omega,
    levyDyadicPoint_even,levyDyadicTent_grid_zero _ _ _ _ le_rfl,levyDyadicTent_mid,
    ite_eq_right hmk.symm,sub_self,mul_zero]

end ProSto.Brownian
