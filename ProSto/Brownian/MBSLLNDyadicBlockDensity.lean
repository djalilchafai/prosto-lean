import ProSto.Brownian.MBSLLNDyadicFloorApproximation
import ProSto.Brownian.MBSLLNDyadicGridFamily

/-!
# Dyadic grid points approximate every time in the Brownian block

Source: `ch-brownien.tex:868–879`. The construction uses the floor of the
normalized block coordinate, exactly the usual left dyadic approximation.
-/

open Filter Topology
open scoped NNReal

namespace ProSto.Brownian

noncomputable def dyadicBlockFloorIndex (u : ℝ) (m : ℕ) : ℕ :=
  2 ^ m + ⌊u * (2 : ℝ) ^ m⌋₊

theorem dyadicBlockGridFloorTime_mem
    (n m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    2 ^ n ≤ dyadicBlockGridTime n (m + 1) (dyadicBlockFloorIndex u m) ∧
    dyadicBlockGridTime n (m + 1) (dyadicBlockFloorIndex u m) ≤ 2 ^ (n + 1) := by
  have hfloor : ⌊u * (2 : ℝ) ^ m⌋₊ ≤ 2 ^ m := by
    have hfl : (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ m :=
      Nat.floor_le (by positivity)
    have hu' : u * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m := by
      calc
        u * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hu1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        _ = (2 : ℝ) ^ m := by ring
    have hc : (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) < (2 : ℝ) ^ m + 1 := by
      calc
        (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ m := hfl
        _ ≤ (2 : ℝ) ^ m := hu'
        _ < (2 : ℝ) ^ m + 1 := by norm_num
    have hcast : ⌊u * (2 : ℝ) ^ m⌋₊ < 2 ^ m + 1 := by exact_mod_cast hc
    omega
  have hk : dyadicBlockFloorIndex u m ≤ 2 ^ (m + 1) := by
    dsimp [dyadicBlockFloorIndex]
    rw [pow_succ]
    omega
  have hTime := dyadicBlockGridTime_le_terminal n (m + 1)
      (dyadicBlockFloorIndex u m)
  constructor
  · have hindex : 2 ^ m ≤ dyadicBlockFloorIndex u m := by
      dsimp [dyadicBlockFloorIndex]
      omega
    exact dyadicBlockGridTime_lower_on_block n (m + 1)
      (dyadicBlockFloorIndex u m) (by simpa using hindex) (by omega)
  · exact hTime

theorem dyadicBlockFloorIndex_le (u : ℝ) (m : ℕ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) : dyadicBlockFloorIndex u m ≤ 2 ^ (m + 1) := by
  have hfloor : ⌊u * (2 : ℝ) ^ m⌋₊ ≤ 2 ^ m := by
    have hfl : (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ m :=
      Nat.floor_le (by positivity)
    have hu' : u * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m := by
      calc
        u * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hu1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        _ = (2 : ℝ) ^ m := by ring
    have hc : (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) < (2 : ℝ) ^ m + 1 := by
      calc
        (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ m := hfl
        _ ≤ (2 : ℝ) ^ m := hu'
        _ < (2 : ℝ) ^ m + 1 := by norm_num
    have hcast : ⌊u * (2 : ℝ) ^ m⌋₊ < 2 ^ m + 1 := by exact_mod_cast hc
    omega
  dsimp [dyadicBlockFloorIndex]
  rw [pow_succ]
  omega

theorem dyadicBlockGridFloorTime_coe_eq
    (n m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (dyadicBlockGridTime n (m + 1) (dyadicBlockFloorIndex u m) : ℝ) =
      (2 : ℝ) ^ n + (2 : ℝ) ^ n * dyadicFloorApproximation u m := by
  let k := dyadicBlockFloorIndex u m
  have hk : k ≤ 2 ^ (m + 1) := dyadicBlockFloorIndex_le u m hu hu1
  have hMin : min ((2 : ℝ≥0) ^ (n + 1))
      ((k : ℝ≥0) * (2 : ℝ≥0) ^ (n + 1) / (2 : ℝ≥0) ^ (m + 1)) =
      (k : ℝ≥0) * (2 : ℝ≥0) ^ (n + 1) / (2 : ℝ≥0) ^ (m + 1) := by
    apply min_eq_right
    apply (div_le_iff₀ (pow_pos (by norm_num) _)).2
    have hk' : (k : ℝ≥0) ≤ (2 : ℝ≥0) ^ (m + 1) := by exact_mod_cast hk
    calc
      (k : ℝ≥0) * (2 : ℝ≥0) ^ (n + 1) ≤
          (2 : ℝ≥0) ^ (m + 1) * (2 : ℝ≥0) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = (2 : ℝ≥0) ^ (n + 1) * (2 : ℝ≥0) ^ (m + 1) := by ring
  dsimp [dyadicBlockGridTime]
  rw [hMin]
  dsimp [k, dyadicBlockFloorIndex, dyadicFloorApproximation]
  push_cast
  have hpowN : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by
    rw [pow_succ]
  have hpowM : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [hpowN, hpowM]
  field_simp

theorem tendsto_dyadicBlockGridFloorTime
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun m => (dyadicBlockGridTime n (m + 1)
      (dyadicBlockFloorIndex u m) : ℝ)) atTop
      (𝓝 ((2 : ℝ) ^ n + (2 : ℝ) ^ n * u)) := by
  have hFloor := tendsto_dyadicFloorApproximation u hu
  have hFormula : ∀ m, (dyadicBlockGridTime n (m + 1)
      (dyadicBlockFloorIndex u m) : ℝ) =
      (2 : ℝ) ^ n + (2 : ℝ) ^ n * dyadicFloorApproximation u m :=
    fun m => dyadicBlockGridFloorTime_coe_eq n m u hu hu1
  have hLimit : Tendsto (fun m : ℕ => (2 : ℝ) ^ n +
      (2 : ℝ) ^ n * dyadicFloorApproximation u m) atTop
      (𝓝 ((2 : ℝ) ^ n + (2 : ℝ) ^ n * u)) := by
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hFloor)
  exact hLimit.congr' (Filter.Eventually.of_forall fun m => (hFormula m).symm)

noncomputable def dyadicBlockGridApproxPoint (n : ℕ)
    (x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) (m : ℕ) :
    Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
  let a : ℝ := (2 : ℝ) ^ n
  let u : ℝ := (x.1 - a) / a
  have ha : 0 < a := by positivity
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr x.2.1) ha.le
  have hpow : (2 : ℝ) ^ (n + 1) = a * 2 := by
    dsimp [a]
    rw [pow_succ]
  have hnum : x.1 - a ≤ a := by nlinarith [x.2.2, hpow]
  have hu1 : u ≤ 1 := (div_le_one ha).2 hnum
  let t := dyadicBlockGridTime n (m + 1) (dyadicBlockFloorIndex u m)
  have ht := dyadicBlockGridFloorTime_mem n m u hu hu1
  rcases ht with ⟨htl, hth⟩
  exact ⟨(t : ℝ), ⟨by exact_mod_cast htl, by exact_mod_cast hth⟩⟩

theorem tendsto_dyadicBlockGridApproxPoint
    (n : ℕ) (x : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) :
    Tendsto (fun m => dyadicBlockGridApproxPoint n x m) atTop (𝓝 x) := by
  let a : ℝ := (2 : ℝ) ^ n
  let u : ℝ := (x.1 - a) / a
  have ha : 0 < a := by positivity
  have hu : 0 ≤ u := by
    dsimp [u, a]
    exact div_nonneg (sub_nonneg.mpr x.2.1) (by positivity)
  have hpow : (2 : ℝ) ^ (n + 1) = a * 2 := by
    dsimp [a]
    rw [pow_succ]
  have hnum : x.1 - a ≤ a := by nlinarith [x.2.2, hpow]
  have hu1 : u ≤ 1 := (div_le_one ha).2 hnum
  have hreal := tendsto_dyadicBlockGridFloorTime n u hu hu1
  have htarget : a + a * u = x.1 := by
    dsimp [u]
    field_simp
    ring
  have hreal' : Tendsto (fun m => (dyadicBlockGridApproxPoint n x m).1)
      atTop (𝓝 x.1) := by
    simpa [dyadicBlockGridApproxPoint, a, u, htarget] using hreal
  exact tendsto_subtype_rng.mpr hreal'

theorem denseRange_dyadicBlockGridApproxPoint (n : ℕ) :
    DenseRange (fun p : Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) × ℕ =>
      dyadicBlockGridApproxPoint n p.1 p.2) := by
  intro x
  apply Metric.mem_closure_range_iff_nat.mpr
  intro N
  have hlim := tendsto_dyadicBlockGridApproxPoint n x
  have hε : 0 < (1 : ℝ) / (N + 1) := by positivity
  have hev : ∀ᶠ m : ℕ in atTop,
      dyadicBlockGridApproxPoint n x m ∈ Metric.ball x (1 / (N + 1)) :=
    hlim (Metric.ball_mem_nhds x hε)
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨(x, m), ?_⟩
  simpa [Metric.mem_ball, dist_comm] using hm

end ProSto.Brownian
