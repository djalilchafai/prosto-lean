import ProSto.Brownian.ItoSourceBoundedDyadicDensity
import ProSto.Brownian.ItoSourceElementaryCadlagConvention

/-! The actual dyadic left sampler is a finite adapted elementary process
on the finite physical horizon, up to the deterministic terminal time.
The endpoint convention is kept explicit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

def itoSourceDyadicGrid (T : ℝ≥0) (m : ℕ) (i : ℕ) : ℝ≥0 := T * (i : ℝ≥0)/(2 : ℝ≥0)^m

lemma itoSourceDyadicGrid_monotone (T : ℝ≥0) (m : ℕ) : Monotone (itoSourceDyadicGrid T m) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (show (0 : ℝ≥0) ≤ T from bot_le)) (by positivity)

lemma itoSourceDyadicGrid_zero (T : ℝ≥0) (m : ℕ) : itoSourceDyadicGrid T m 0=0 := by
  simp [itoSourceDyadicGrid]

lemma itoSourceDyadicGrid_terminal (T : ℝ≥0) (m : ℕ) : itoSourceDyadicGrid T m (2^m)=T := by
  simp [itoSourceDyadicGrid]

lemma itoSourceDyadicSampleTime_grid (T : ℝ≥0) (m : ℕ) (r : ℝ) :
    itoSourceDyadicSampleTime T m r=itoSourceDyadicGrid T m
      (Nat.floor ((2 : ℝ)^m * (itoSourceTimeChart T r : ℝ))) := by
  apply NNReal.eq
  change (T : ℝ) * ((Nat.floor ((2 : ℝ)^m * (itoSourceTimeChart T r : ℝ)) : ℝ)/(2 : ℝ)^m)=
    (T : ℝ) * (Nat.floor ((2 : ℝ)^m * (itoSourceTimeChart T r : ℝ)) : ℝ)/(2 : ℝ)^m
  ring

lemma itoSourceDyadicGrid_cell (T : ℝ≥0) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 (T : ℝ)) :
    let q := Nat.floor ((2 : ℝ)^m * (itoSourceTimeChart T r : ℝ))
    q < 2^m ∧ r ∈ Ico (itoSourceDyadicGrid T m q : ℝ) (itoSourceDyadicGrid T m (q+1) : ℝ) := by
  have hT : 0 < T := by exact_mod_cast lt_trans hr.1 hr.2
  have hTr : 0 < (T : ℝ) := hT
  have hM : 0 < (2 : ℝ)^m := by positivity
  rw [itoSourceTimeChart_coe hT ⟨hr.1,hr.2.le⟩]
  dsimp only
  have hx : 0 ≤ (2 : ℝ)^m*(r/(T : ℝ)) := mul_nonneg hM.le (div_nonneg hr.1.le hTr.le)
  have hqlo := Nat.floor_le hx
  have hqhi := Nat.lt_floor_add_one ((2 : ℝ)^m*(r/(T : ℝ)))
  constructor
  · apply (Nat.floor_lt hx).mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact mul_lt_of_lt_one_right hM ((div_lt_one hTr).mpr hr.2)
  · simp only [mem_Ico,itoSourceDyadicGrid]
    push_cast
    change (T : ℝ)*(Nat.floor ((2 : ℝ)^m*(r/(T : ℝ))) : ℝ)/(2 : ℝ)^m ≤ r ∧
      r < (T : ℝ)*((Nat.floor ((2 : ℝ)^m*(r/(T : ℝ))) : ℝ)+1)/(2 : ℝ)^m
    constructor
    · apply (div_le_iff₀ hM).mpr
      have hh := mul_le_mul_of_nonneg_left hqlo hTr.le
      have he : (T : ℝ)*((2 : ℝ)^m*(r/(T : ℝ)))=r*(2 : ℝ)^m := by field_simp
      rw [he] at hh
      exact hh
    · apply (lt_div_iff₀ hM).mpr
      have hh := mul_lt_mul_of_pos_left hqhi hTr
      have he : (T : ℝ)*((2 : ℝ)^m*(r/(T : ℝ)))=r*(2 : ℝ)^m := by field_simp
      rw [he] at hh
      simpa only [Nat.cast_add,Nat.cast_one] using hh

/-- Equality holds inside the horizon, including grid knots, and explicitly
excludes T where the càdlàg elementary representative is zero. -/
theorem itoSourceDyadicElementary_identity {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 (T : ℝ)) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m)
      (fun i => H (itoSourceDyadicGrid T m i)) (2^m) r ω =
        H (itoSourceDyadicSampleTime T m r) ω := by
  classical
  let q := Nat.floor ((2 : ℝ)^m * (itoSourceTimeChart T r : ℝ))
  have hc := itoSourceDyadicGrid_cell T m hr
  change q < 2^m ∧ r ∈ Ico (itoSourceDyadicGrid T m q : ℝ) (itoSourceDyadicGrid T m (q+1) : ℝ) at hc
  rw [itoSourceDyadicSampleTime_grid]
  unfold itoSourceElementaryCadlagIntegrand
  rw [Finset.sum_eq_single q]
  · simp only [ite_eq_left hc.2]
    rfl
  · intro j hj hjq
    apply ite_eq_right
    intro hjr
    have hτ := itoSourceDyadicGrid_monotone T m
    rcases lt_or_gt_of_ne hjq with hh | hh
    · have ht : (itoSourceDyadicGrid T m (j+1) : ℝ) ≤ itoSourceDyadicGrid T m q := by
        exact_mod_cast hτ (Nat.succ_le_of_lt hh)
      exact (not_lt.mpr (hc.2.1.trans' ht)) hjr.2
    · have ht : (itoSourceDyadicGrid T m (q+1) : ℝ) ≤ itoSourceDyadicGrid T m j := by
        exact_mod_cast hτ (Nat.succ_le_of_lt hh)
      exact (not_lt.mpr (ht.trans hjr.1)) hc.2.2
  · intro hq
    exact (hq (Finset.mem_range.mpr hc.1)).elim

end
end ProSto.Brownian
