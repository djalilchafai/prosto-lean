import ProSto.Brownian.DonskerPolygonal

/-! Deterministic ramp weights for the exact polygonal interpolation.
Their increments are nonnegative, at most one, and have total mass equal
to the elapsed (unscaled) time. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerRamp (t : ℝ≥0) (k : ℕ) : ℝ := min 1 (max 0 ((t : ℝ)-k))

theorem donskerRamp_nonneg (t : ℝ≥0) (k : ℕ) : 0 ≤ donskerRamp t k :=
  le_min (by norm_num) (le_max_left _ _)

theorem donskerRamp_le_one (t : ℝ≥0) (k : ℕ) : donskerRamp t k ≤ 1 := min_le_left _ _

theorem donskerRamp_mono (k : ℕ) : Monotone (fun t => donskerRamp t k) := by
  intro s t hst
  have hR : (s : ℝ) ≤ (t : ℝ) := hst
  exact min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right hR (k : ℝ)))

theorem donskerRamp_of_lt_floor (t : ℝ≥0) (k : ℕ) (hk : k < ⌊(t : ℝ)⌋₊) :
    donskerRamp t k = 1 := by
  have hle : (⌊(t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) := Nat.floor_le t.2
  have hk' : (k : ℝ)+1 ≤ (⌊(t : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk
  have hpos : 0 ≤ (t : ℝ)-k := sub_nonneg.mpr
    ((show (k : ℝ) ≤ (⌊(t : ℝ)⌋₊ : ℝ) from by exact_mod_cast hk.le).trans hle)
  have hone : 1 ≤ (t : ℝ)-k := (le_sub_iff_add_le).mpr (by
    simpa only [add_comm] using hk'.trans hle)
  simp only [donskerRamp, max_eq_right hpos, min_eq_left hone]

theorem donskerRamp_at_floor (t : ℝ≥0) :
    donskerRamp t ⌊(t : ℝ)⌋₊ = (t : ℝ)-⌊(t : ℝ)⌋₊ := by
  have hlo : (⌊(t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) := Nat.floor_le t.2
  have hhi := (Nat.lt_floor_add_one (t : ℝ)).le
  have hpos : 0 ≤ (t : ℝ)-(⌊(t : ℝ)⌋₊ : ℝ) := sub_nonneg.mpr hlo
  have hone : (t : ℝ)-(⌊(t : ℝ)⌋₊ : ℝ) ≤ 1 := by linarith
  simp only [donskerRamp, max_eq_right hpos, min_eq_right hone]

theorem donskerRamp_of_floor_lt (t : ℝ≥0) (k : ℕ) (hk : ⌊(t : ℝ)⌋₊ < k) :
    donskerRamp t k = 0 := by
  have hlo := Nat.lt_floor_add_one (t : ℝ)
  have hk' : (⌊(t : ℝ)⌋₊ : ℝ)+1 ≤ k := by exact_mod_cast hk
  have hnonpos : (t : ℝ)-k ≤ 0 := by linarith
  simp only [donskerRamp, max_eq_left hnonpos, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem donskerPolygonal_eq_ramp_sum (x : ℕ → ℝ) (t : ℝ≥0) (N : ℕ)
    (hN : ⌊(t : ℝ)⌋₊+1 ≤ N) :
    donskerPolygonal x t = ∑ k ∈ Finset.range N, donskerRamp t k * x k := by
  have hs : (∑ k ∈ Finset.range (⌊(t : ℝ)⌋₊+1), donskerRamp t k*x k) =
      ∑ k ∈ Finset.range N, donskerRamp t k*x k := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro k hk hnot
    have hlarge : ⌊(t : ℝ)⌋₊ < k := by
      have hh : ¬ k < ⌊(t : ℝ)⌋₊+1 := by simpa only [Finset.mem_range] using hnot
      omega
    rw [donskerRamp_of_floor_lt t k hlarge, zero_mul]
  rw [← hs, Finset.sum_range_succ, donskerRamp_at_floor]
  unfold donskerPolygonal
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [donskerRamp_of_lt_floor t k (Finset.mem_range.mp hk), one_mul]

theorem donskerRamp_sum (t : ℝ≥0) (N : ℕ) (hN : ⌊(t : ℝ)⌋₊+1 ≤ N) :
    (∑ k ∈ Finset.range N, donskerRamp t k) = (t : ℝ) := by
  have hh := donskerPolygonal_eq_ramp_sum (fun _ => (1 : ℝ)) t N hN
  simpa only [donskerPolygonal, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, add_sub_cancel] using hh.symm

end ProSto.Brownian
