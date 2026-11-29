import ProSto.Brownian.VectorTimeInversionSourceGaussian

/-! The actual vector finite-dimensional Brownian increment laws follow from
joint Gaussianity and the calculated covariance; no independence/law contract
for the inverted process is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsEnglishSourceBrownian.timeInversion_coordinate_preBrownian
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (i : Fin d) :
    IsPreBrownianReal (fun t ω => sourceVectorTimeInversion B t ω i) P :=
  timeInverted_isPreBrownianReal (hB.zeroStart_coordinate_isBrownianReal h0 i).toIsPreBrownianReal

theorem IsEnglishSourceBrownian.timeInversion_cross_increment_covariance
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (i j : Fin d) (hij : i ≠ j) (s t u v : ℝ≥0) :
    covariance (fun ω => sourceVectorTimeInversion B t ω i-sourceVectorTimeInversion B s ω i)
      (fun ω => sourceVectorTimeInversion B v ω j-sourceVectorTimeInversion B u ω j) P = 0 := by
  have hm (r : ℝ≥0) (l : Fin d) : MemLp (fun ω => sourceVectorTimeInversion B r ω l) 2 P :=
    ((hB.timeInversion_isGaussianProcess h0).hasGaussianLaw_eval r).eval l |>.memLp_two
  rw [covariance_fun_sub_fun_sub (hm t i) (hm s i) (hm v j) (hm u j),
    hB.timeInversion_coordinate_covariance h0 i j t v,
    hB.timeInversion_coordinate_covariance h0 i j t u,
    hB.timeInversion_coordinate_covariance h0 i j s v,
    hB.timeInversion_coordinate_covariance h0 i j s u]
  simp [hij]

theorem IsEnglishSourceBrownian.timeInversion_increment_law
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => sourceVectorTimeInversion B t ω-sourceVectorTimeInversion B s ω)
      (sourceBrownianGaussian d (t-s)) P := by
  have hl (i : Fin d) : HasLaw (fun ω => sourceVectorTimeInversion B t ω i-sourceVectorTimeInversion B s ω i)
      (gaussianReal 0 (t-s)) P := by
    have hh := (hB.timeInversion_coordinate_preBrownian h0 i).hasLaw_sub t s
    have hv : nndist (t : ℝ) (s : ℝ) = t-s := by
      apply NNReal.eq
      rw [coe_nndist,Real.dist_eq,NNReal.coe_sub hst,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]
    change HasLaw (fun ω => sourceVectorTimeInversion B t ω i-sourceVectorTimeInversion B s ω i)
      (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P at hh
    rw [hv] at hh
    exact hh
  have hG := (hB.timeInversion_isGaussianProcess h0).hasGaussianLaw_fun_sub (s := t) (t := s)
  have hi : iIndepFun (fun i : Fin d => fun ω => sourceVectorTimeInversion B t ω i-sourceVectorTimeInversion B s ω i) P := by
    apply hG.iIndepFun_of_covariance_eq_zero
    intro i j hij
    exact hB.timeInversion_cross_increment_covariance h0 i j hij s t s t
  exact (iIndepFun_iff_hasLaw_pi_pi hl).mp hi

theorem IsEnglishSourceBrownian.timeInversion_hasIndepIncrements
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    HasIndepIncrements (sourceVectorTimeInversion B) P := by
  intro n u hu
  have hG := (hB.timeInversion_isGaussianProcess h0).hasGaussianLaw_increments (t := u)
  apply hG.iIndepFun_of_covariance_eval
  intro a b hab i j
  by_cases hij : i=j
  · subst j
    have hi := (hB.timeInversion_coordinate_preBrownian h0 i).hasIndepIncrements n u hu
    exact (hi.indepFun hab).covariance_eq_zero (hG.eval a |>.eval i |>.memLp_two)
      (hG.eval b |>.eval i |>.memLp_two)
  · exact hB.timeInversion_cross_increment_covariance h0 i j hij
      (u a.castSucc) (u a.succ) (u b.castSucc) (u b.succ)

end ProSto.Brownian
