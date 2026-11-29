import ProSto.Brownian.GaussianInverseSquareDensity
import Mathlib.Probability.CDF

/-! Normal-CDF identities for the archived Levy-CDF claim,
ch-brownien.tex:1236–1237. Symmetry and absence of atoms give the exact
normalization; no claimed CDF identity is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem levyGaussian_reflected_Iic (r : ℝ) :
    (gaussianReal 0 1).real (Iic (-r)) = (gaussianReal 0 1).real (Ici r) := by
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have h := congrArg (fun ν : Measure ℝ => ν.real (Iic (-r))) hs
  rw [map_measureReal_apply measurable_neg measurableSet_Iic] at h
  have he : (fun x : ℝ => -x) ⁻¹' Iic (-r) = Ici r := by
    ext x; simp
  rw [he] at h
  exact h.symm

theorem levyGaussian_Ici_eq_Ioi (r : ℝ) :
    (gaussianReal 0 1).real (Ici r) = (gaussianReal 0 1).real (Ioi r) := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  exact measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton r)).symm

theorem levyGaussian_cdf_zero : cdf (gaussianReal 0 1) 0 = (1/2 : ℝ) := by
  have hs := levyGaussian_reflected_Iic 0
  simp only [neg_zero, levyGaussian_Ici_eq_Ioi] at hs
  have ht := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) measurableSet_Iic (s := Iic (0 : ℝ))
  simp only [compl_Iic, probReal_univ] at ht
  rw [cdf_eq_real]
  linarith

theorem levyGaussian_abs_tail (r : ℝ) (hr : 0 < r) :
    (gaussianReal 0 1).real {x : ℝ | r ≤ |x|} = 2*(1-cdf (gaussianReal 0 1) r) := by
  have he : {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici]
    constructor
    · intro h
      by_cases hx : 0 ≤ x
      · right; simpa only [abs_of_nonneg hx] using h
      · left
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        linarith
    · rintro (h | h)
      · exact (show r ≤ -x by linarith).trans (neg_le_abs x)
      · exact h.trans (le_abs_self x)
  have hd : Disjoint (Iic (-r)) (Ici r) := by
    apply disjoint_left.mpr
    intro x hx hy
    change x ≤ -r at hx
    change r ≤ x at hy
    linarith
  rw [he, measureReal_union hd measurableSet_Ici,
    levyGaussian_reflected_Iic, levyGaussian_Ici_eq_Ioi]
  have ht := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) measurableSet_Iic (s := Iic r)
  simp only [compl_Iic, probReal_univ] at ht
  rw [cdf_eq_real]
  linarith

end ProSto.Brownian
