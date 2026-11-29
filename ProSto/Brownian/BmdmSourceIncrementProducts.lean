import ProSto.Brownian.BmdmSourceConditionalMeans
import Mathlib.Probability.Independence.Integration

/-! Independent Gaussian coordinate increments give the exact source
conditional covariance, including off-diagonal and equal-time cases. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownianFromStart.increment_product_mean
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j k : Fin d) :
    (∫ ω, (B t ω j-B s ω j)*(B t ω k-B s ω k) ∂P) =
      ((t : ℝ)-(s : ℝ))*(if j=k then 1 else 0) := by
  classical
  have hm (i : Fin d) : (∫ ω, (B t ω i-B s ω i) ∂P)=0 := by
    rw [(hB.coordinate_increment_law s t hst i).integral_eq, integral_id_gaussianReal]
  by_cases hjk : j=k
  · subst k
    have hv := (hB.coordinate_increment_law s t hst j).variance_eq
    rw [variance_id_gaussianReal, variance_eq_sub (hB.coordinate_increment_memLp s t hst j)] at hv
    simpa only [hm, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
      pow_two, Pi.mul_apply, NNReal.coe_sub hst, ite_true, mul_one] using hv
  · have hi : iIndepFun (fun i : Fin d => fun ω => B t ω i-B s ω i) P :=
      (iIndepFun_iff_hasLaw_pi_pi (fun i => hB.coordinate_increment_law s t hst i)).mpr
        (hB.increment_law_le s t hst)
    have he := (hi.indepFun hjk).integral_mul_eq_mul_integral
      (hB.coordinate_increment_memLp s t hst j).aestronglyMeasurable
      (hB.coordinate_increment_memLp s t hst k).aestronglyMeasurable
    simpa only [hm, Pi.mul_apply, zero_mul, ite_eq_right hjk, mul_zero] using he

theorem IsSourceFilteredBrownianFromStart.increment_product_conditional
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j k : Fin d) :
    P[(fun ω => (B t ω j-B s ω j)*(B t ω k-B s ω k)) | F s] =ᵐ[P]
      fun _ => ((t : ℝ)-(s : ℝ))*(if j=k then 1 else 0) := by
  let D := fun ω => B t ω-B s ω
  have hD : Measurable D := ((hB.adapted t).mono (F.le t) le_rfl).sub
    ((hB.adapted s).mono (F.le s) le_rfl)
  have hg : Measurable (fun x : Fin d → ℝ => x j*x k) := by fun_prop
  have hs : StronglyMeasurable[MeasurableSpace.comap D inferInstance]
      (fun ω => (B t ω j-B s ω j)*(B t ω k-B s ω k)) :=
    (hg.comp (comap_measurable D)).stronglyMeasurable
  have h := condExp_indep_eq hD.comap_le (F.le s) hs (hB.increment_indep_le s t hst)
  simpa only [hB.increment_product_mean s t hst j k] using h

end ProSto.Brownian
