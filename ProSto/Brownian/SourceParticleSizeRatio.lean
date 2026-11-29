import Mathlib.Tactic.NormNum

/-! Conditional arithmetic of the mastic/water diameter comparison in the
Brownian chapter. The measured radii are inputs to the computation. -/

namespace ProSto.Brownian

/-- Convert the printed micrometer radius to nanometers before comparing
diameters. The relative difference from the rounded value 3000 is 2/51. -/
theorem source_particle_size_ratio :
    let grainRadiusNm : ℚ := 0.53 * 1000
    let waterRadiusNm : ℚ := 0.17
    let ratio := (2 * grainRadiusNm) / (2 * waterRadiusNm)
    ratio = 53000/17 ∧ 3117 < ratio ∧ ratio < 3118 ∧
      (ratio - 3000) / 3000 = 2/51 := by
  norm_num

end ProSto.Brownian
