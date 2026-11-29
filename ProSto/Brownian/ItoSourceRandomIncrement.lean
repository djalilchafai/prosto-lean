import ProSto.Brownian.BmdmSourceIncrementProducts
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Primitive random-coefficient Itô increment estimates on the original
filtered Brownian space. Only the actual coefficient's L2 membership and
past measurability are inputs; independence, moments and conditional means
are derived from the accepted primitive Brownian definition. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSource_coefficient_increment_indep
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) : IndepFun U (fun ω => B t ω j - B s ω j) P := by
  have h : IndepFun U (fun ω => B t ω - B s ω) P :=
    indep_of_indep_of_le_left (hB.increment_indep_le s t hst).symm hU.comap_le
  exact h.comp measurable_id (measurable_pi_apply j)

lemma itoSource_random_increment_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    MemLp (fun ω => U ω * (B t ω j - B s ω j)) 2 P := by
  have hD2 := hB.coordinate_increment_memLp s t hst j
  have hi := (itoSource_coefficient_increment_indep hB hst j hU).comp
    (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hs := hi.integrable_mul hU2.integrable_sq hD2.integrable_sq
  apply (memLp_two_iff_integrable_sq (hU2.aestronglyMeasurable.mul hD2.aestronglyMeasurable)).mpr
  convert hs using 1
  funext ω
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  ring

lemma itoSource_random_increment_isometry
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    (∫ ω, (U ω * (B t ω j - B s ω j)) ^ 2 ∂P) =
      ((t : ℝ) - (s : ℝ)) * ∫ ω, (U ω)^2 ∂P := by
  have hD2 := hB.coordinate_increment_memLp s t hst j
  have hi := (itoSource_coefficient_increment_indep hB hst j hU).comp
    (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hf := hi.integral_fun_mul_eq_mul_integral
    hU2.integrable_sq.aestronglyMeasurable hD2.integrable_sq.aestronglyMeasurable
  have hmean : (∫ ω, (B t ω j - B s ω j)^2 ∂P) = (t : ℝ) - (s : ℝ) := by
    simpa only [pow_two, ite_true, mul_one] using hB.increment_product_mean s t hst j j
  simp only [Function.comp_apply, id_eq] at hf
  simp_rw [mul_pow]
  rw [hf, hmean, mul_comm]

lemma itoSource_increment_condExp_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    P[(fun ω => B t ω j - B s ω j) | F s] =ᵐ[P] 0 := by
  let D := fun ω => B t ω - B s ω
  have hD : Measurable D := ((hB.adapted t).mono (F.le t) le_rfl).sub
    ((hB.adapted s).mono (F.le s) le_rfl)
  have hm : StronglyMeasurable[MeasurableSpace.comap D inferInstance]
      (fun ω => B t ω j - B s ω j) :=
    ((measurable_pi_apply j).comp (comap_measurable D)).stronglyMeasurable
  have hc := condExp_indep_eq hD.comap_le (F.le s) hm (hB.increment_indep_le s t hst)
  have hmean : (∫ ω, B t ω j - B s ω j ∂P) = 0 := by
    rw [(hB.coordinate_increment_law s t hst j).integral_eq, integral_id_gaussianReal]
  filter_upwards [hc] with ω hω
  change P[(fun ω => B t ω j - B s ω j) | F s] ω = 0
  simpa only [hmean] using hω

lemma itoSource_random_increment_condExp_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    P[(fun ω => U ω * (B t ω j - B s ω j)) | F s] =ᵐ[P] 0 := by
  have hp := condExp_mul_of_stronglyMeasurable_left hU.stronglyMeasurable
    ((itoSource_random_increment_memLp hB hst j hU hU2).integrable (by norm_num))
    ((hB.coordinate_increment_memLp s t hst j).integrable (by norm_num))
  filter_upwards [hp, itoSource_increment_condExp_zero hB hst j] with ω hω hz
  change P[U * (fun ω => B t ω j - B s ω j) | F s] ω = 0
  change P[U * (fun ω => B t ω j - B s ω j) | F s] ω = U ω * P[(fun ω => B t ω j - B s ω j) | F s] ω at hω
  change P[(fun ω => B t ω j - B s ω j) | F s] ω = 0 at hz
  rw [hz, mul_zero] at hω
  exact hω

end
end ProSto.Brownian
