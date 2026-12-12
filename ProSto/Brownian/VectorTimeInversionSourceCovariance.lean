import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The original source's diagonal vector covariance is derived from its
primitive independent increments and product Gaussian marginals. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsEnglishSourceBrownian.zeroStart_coordinate_covariance
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (i j : Fin d) (s t : ℝ≥0) :
    covariance (fun ω => B s ω i) (fun ω => B t ω j) P =
      if i=j then min (s : ℝ) t else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    simpa using (hB.zeroStart_coordinate_isBrownianReal h0 i).toIsPreBrownianReal.covariance_eval s t
  rw [ite_eq_right hij]
  have hm (r : ℝ≥0) (l : Fin d) : MemLp (fun ω => B r ω l) 2 P :=
    ((hB.zeroStart_isGaussianProcess h0).hasGaussianLaw_eval r).eval l |>.memLp_two
  have hs (r : ℝ≥0) (i j : Fin d) (hij : i ≠ j) : covariance (fun ω => B r ω i) (fun ω => B r ω j) P = 0 := by
    have hl (l : Fin d) : HasLaw (fun ω => B r ω l) (gaussianReal 0 r) P :=
      ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 r) l).hasLaw).comp
        (hB.zeroStart_hasLaw h0 r)
    have hi : iIndepFun (fun l : Fin d => fun ω => B r ω l) P :=
      (iIndepFun_iff_hasLaw_pi_pi hl).mpr (hB.zeroStart_hasLaw h0 r)
    exact (hi.indepFun hij).covariance_eq_zero (hm r i) (hm r j)
  have forward (s t : ℝ≥0) (hst : s ≤ t) (i j : Fin d) (hij : i ≠ j) :
      covariance (fun ω => B s ω i) (fun ω => B t ω j) P = 0 := by
    have hi : IndepFun (fun ω => B s ω i) (fun ω => B t ω j-B s ω j) P :=
      (hB.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := s) (t := t) bot_le hst h0).comp
        (measurable_pi_apply i) (measurable_pi_apply j)
    have he : (fun ω => B t ω j) = (fun ω => (B t ω j-B s ω j)+B s ω j) := by funext ω;ring
    rw [he]
    change covariance (fun ω => B s ω i)
      (((fun ω => B t ω j)-(fun ω => B s ω j))+(fun ω => B s ω j)) P = 0
    rw [covariance_add_right (hm s i) ((hm t j).sub (hm s j)) (hm s j)]
    change covariance (fun ω => B s ω i) (fun ω => B t ω j-B s ω j) P +
      covariance (fun ω => B s ω i) (fun ω => B s ω j) P = 0
    rw [hi.covariance_eq_zero (hm s i) ((hm t j).sub (hm s j)),hs s i j hij,zero_add]
  by_cases hst : s ≤ t
  · exact forward s t hst i j hij
  · rw [covariance_comm]
    exact forward t s (le_of_not_ge hst) j i (Ne.symm hij)

end ProSto.Brownian
