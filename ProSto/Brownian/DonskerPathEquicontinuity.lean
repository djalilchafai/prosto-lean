import Mathlib

/-! Deterministic local equicontinuity from prescribed compact-horizon
moduli. These are the constraints used to construct genuine compact sets
of trajectories, rather than an assumed tightness criterion. -/
open Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_modulus_equicontinuous {ι : Type*} (F : ι → ℝ≥0 → ℝ)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ R j, 0 < δ R j)
    (hmod : ∀ (i : ι) (R j : ℕ) (s t : ℝ≥0), s ≤ (R : ℝ≥0)+1 → t ≤ (R : ℝ≥0)+1 →
      dist s t ≤ δ R j → |F i s-F i t| ≤ 1/((j : ℝ)+1)) : Equicontinuous F := by
  have hlim : Tendsto (fun j : ℕ => 1/((j : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  intro t
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let R := Nat.ceil (t : ℝ)
  have hceil : (t : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  refine ⟨min (δ R j) 1, lt_min (hδ R j) zero_lt_one, fun s hs i => ?_⟩
  have hs1 : dist s t < 1 := hs.trans_le (min_le_right _ _)
  have hsRreal : (s : ℝ)-(t : ℝ) < 1 := by
    have hh : |(s : ℝ)-(t : ℝ)| < 1 := by simpa only [NNReal.dist_eq] using hs1
    exact (le_abs_self _).trans_lt hh
  have htR : t ≤ (R : ℝ≥0)+1 := by
    have hh : (t : ℝ) ≤ (R : ℝ)+1 := by linarith
    exact_mod_cast hh
  have hsR : s ≤ (R : ℝ≥0)+1 := by
    have hh : (s : ℝ) ≤ (R : ℝ)+1 := by linarith
    exact_mod_cast hh
  have hd : dist t s ≤ δ R j := by
    rw [dist_comm]
    exact hs.le.trans (min_le_left _ _)
  rw [Real.dist_eq]
  exact (hmod i R j t s htR hsR hd).trans_lt hj

end ProSto.Brownian
