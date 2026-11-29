import ProSto.Poisson.BernoulliPoissonSourceRareEventPowers
import Mathlib.Analysis.SpecificLimits.FloorPow

/-! The floor-time interval estimates in `th:ber-poi`. Array index n
denotes the source's positive scaling index n+1. Equal observation times
give exactly empty intervals, including time zero. -/
open Filter
open scoped Topology
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

def sourceBernoulliFloorTime (t : ℝ) (n : ℕ) : ℕ := Nat.floor (t*((n : ℝ)+1))
def sourceBernoulliFloorInterval (s t : ℝ) (n : ℕ) : ℕ :=
  sourceBernoulliFloorTime t n - sourceBernoulliFloorTime s n

theorem sourceBernoulliFloorTime_mono (s t : ℝ) (hst : s ≤ t) (n : ℕ) :
    sourceBernoulliFloorTime s n ≤ sourceBernoulliFloorTime t n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))

theorem sourceBernoulliFloorTime_ratio (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (sourceBernoulliFloorTime t n : ℝ)/((n : ℝ)+1)) atTop (𝓝 t) := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hlo : Tendsto (fun n : ℕ => t-((n : ℝ)+1)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have hn : (0 : ℝ)<(n : ℝ)+1 := by positivity
    apply (le_div_iff₀ hn).mpr
    have hf := Nat.lt_floor_add_one (t*((n : ℝ)+1))
    dsimp only [sourceBernoulliFloorTime]
    field_simp
    nlinarith
  · intro n
    have hn : (0 : ℝ)<(n : ℝ)+1 := by positivity
    apply (div_le_iff₀ hn).mpr
    exact Nat.floor_le (mul_nonneg ht hn.le)

theorem sourceBernoulliFloorInterval_ratio (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => (sourceBernoulliFloorInterval s t n : ℝ)/((n : ℝ)+1))
      atTop (𝓝 (t-s)) := by
  have h := (sourceBernoulliFloorTime_ratio t (hs.trans hst)).sub (sourceBernoulliFloorTime_ratio s hs)
  convert h using 1
  funext n
  simp only [sourceBernoulliFloorInterval,
    Nat.cast_sub (sourceBernoulliFloorTime_mono s t hst n), sub_div]

theorem sourceBernoulliFloorInterval_atTop (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (sourceBernoulliFloorInterval s t) atTop atTop := by
  have hdiff : 0 < t-s := sub_pos.mpr hst
  have hratio := sourceBernoulliFloorInterval_ratio s t hs hst.le
  have hlow : ∀ᶠ n : ℕ in atTop,
      ((t-s)/2)*((n : ℝ)+1) ≤ (sourceBernoulliFloorInterval s t n : ℝ) := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds (by linarith : (t-s)/2<t-s))] with n hn
    exact ((lt_div_iff₀ (by positivity : (0 : ℝ)<(n : ℝ)+1)).mp hn).le
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hl := hn.const_mul_atTop (by positivity : (0 : ℝ)<(t-s)/2)
  have hcast : Tendsto (fun n => (sourceBernoulliFloorInterval s t n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlow hl
  exact tendsto_natCast_atTop_iff.mp hcast

theorem sourceBernoulliFloorInterval_rate (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (p : ℕ → unitInterval) (rate : ℝ)
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (sourceBernoulliFloorInterval s t n : ℝ)*(p n : ℝ))
      atTop (𝓝 ((t-s)*rate)) := by
  have h := (sourceBernoulliFloorInterval_ratio s t hs hst).mul hp
  apply h.congr'
  exact Filter.Eventually.of_forall fun n => by
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp

end ProSto.Poisson
