import ProSto.Basics.StableLevyLocalJ1FiniteJumpPaths
import ProSto.Basics.StableLevyJ1RealFiniteJumpContinuity

/-! Actual half-line finite marked-jump paths converge in the integral
local J1 metric when their positive ordered jump times, marks and initial
constants converge. Finite terminal coincidences are excluded only on a
proved null horizon set under the actual weighting measure. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1FiniteJumpPath_tendsto (k : ℕ)
    (c : ℕ → ℝ) (d : ℝ) (r : Fin k → ℝ≥0) (z : Fin k → ℝ)
    (s : ℕ → Fin k → ℝ≥0) (w : ℕ → Fin k → ℝ)
    (hc : Tendsto c atTop (𝓝 d)) (hr : StrictMono r) (hr0 : ∀ j,0 < r j)
    (hs : ∀ j,Tendsto (fun n => s n j) atTop (𝓝 (r j)))
    (hw : ∀ j,Tendsto (fun n => w n j) atTop (𝓝 (z j))) :
    Tendsto (fun n => stableLevyLocalJ1FiniteJumpPath (c n) (s n) (w n)) atTop
      (𝓝 (stableLevyLocalJ1FiniteJumpPath d r z)) := by
  apply stableLevyLocalJ1Path_tendsto_of_ae_restrictions
  have hzero : ∀ᵐ T : ℝ≥0 ∂stableLevyLocalJ1HorizonLaw,T ≠ 0 := by simp [ae_iff]
  have hknots : ∀ᵐ T : ℝ≥0 ∂stableLevyLocalJ1HorizonLaw,∀ j : Fin k,r j ≠ T := by
    apply ae_all_iff.mpr
    intro j
    simp [ae_iff,eq_comm]
  filter_upwards [hzero,hknots] with T hT hk
  have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
  have hTR : (0 : ℝ) < T := hTpos
  have hmono : StrictMono (fun j => (r j : ℝ)/(T : ℝ)) := by
    intro i j hij
    exact (div_lt_div_iff_of_pos_right hTR).mpr (hr hij)
  have hpos (j : Fin k) : 0 < (r j : ℝ)/(T : ℝ) := div_pos (hr0 j) hTR
  have hne (j : Fin k) : (r j : ℝ)/(T : ℝ) ≠ 1 := by
    intro hj
    apply hk j
    apply NNReal.eq
    exact (div_eq_one_iff_eq hTR.ne').mp hj
  have hlim (j : Fin k) : Tendsto (fun n => (s n j : ℝ)/(T : ℝ)) atTop (𝓝 ((r j : ℝ)/(T : ℝ))) :=
    (NNReal.continuous_coe.continuousAt.tendsto.comp (hs j)).div_const _
  have hfinite := stableLevyJ1RealFiniteJumpPath_tendsto k (fun j => (r j : ℝ)/(T : ℝ)) z
    (fun n j => (s n j : ℝ)/(T : ℝ)) w hmono hpos hne hlim hw
  have hh := stableLevyJ1AddConstant_tendsto c d _ _ hc hfinite
  simpa only [stableLevyLocalJ1FiniteJumpPath_restriction _ _ _ T hTpos] using hh

end ProSto.Basics
