import ProSto.Brownian.SourceLILGeometricLowerBounds

/-! The English LIL proof includes an archived integral and an archived
stronger Mills bound at the original geometric increment event. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace ProSto.Brownian

theorem english_lil_archived_tail_display {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let r := fun n : ℕ => (1 - Real.sqrt (θ : ℝ)) * lliSmallTimeScale (θ ^ n) /
      ((θ : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (1 - (θ : ℝ)))
    ∀ᶠ n : ℕ in atTop,
      P.real (lliGeometricLowerEvent B θ n) =
        (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Ioi (r n), Real.exp (-x ^ 2 / 2) ∧
      r n / ((r n) ^ 2 + 1) * (Real.exp (-(r n) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) ≤
        P.real (lliGeometricLowerEvent B θ n) := by
  let r := fun n : ℕ => (1 - Real.sqrt (θ : ℝ)) * lliSmallTimeScale (θ ^ n) /
    ((θ : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (1 - (θ : ℝ)))
  have hs : Real.sqrt (θ : ℝ) < 1 := by
    simpa using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ θ from θ.property) (show (θ : ℝ) < 1 from hθ1)
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x =
      1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) := by
    simp [gaussianPDFReal]
  filter_upwards [(source_lil_geometric_lower_tail P B hB hm θ hθ hθ1).1,
    lli_geometric_log_eventually_pos θ hθ hθ1] with n hn hl
  have hr : 0 < r n := div_pos
    (mul_pos (sub_pos.mpr hs) (lli_scale_geometric_pos θ hθ n hl))
    (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.sqrt_pos.mpr (sub_pos.mpr hθ1)))
  have hprob : P.real (lliGeometricLowerEvent B θ n) = 1 - cdf (gaussianReal 0 1) (r n) := hn.2.1
  have hc := probReal_add_probReal_compl (μ := gaussianReal 0 1) (s := Iic (r n)) measurableSet_Iic
  rw [compl_Iic, ← cdf_eq_real, ProSto.Gaussian.gaussianMaximumGumbelTail_real] at hc
  change cdf (gaussianReal 0 1) (r n) + (∫ x in Ioi (r n), gaussianPDFReal 0 1 x) = 1 at hc
  have he : P.real (lliGeometricLowerEvent B θ n) = ∫ x in Ioi (r n), gaussianPDFReal 0 1 x := by
    linarith
  change P.real (lliGeometricLowerEvent B θ n) = _ ∧ _ ≤ P.real (lliGeometricLowerEvent B θ n)
  constructor
  · simpa only [hpdf, integral_const_mul] using he
  · have hh := lli_gaussian_mills_lower (r n) hr
    rw [he]
    convert hh using 1
    rw [hpdf]
    ring

end ProSto.Brownian
