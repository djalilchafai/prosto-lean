import ProSto.Brownian.ItoSourceRandomIncrement

/-! Orthogonality of disjoint original-space random-coefficient Brownian
increments. The coefficients may be unbounded and depend on the entire
available past. No independence of the weighted increments is asserted. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSource_random_increment_measurable_at_right
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U : Ω → ℝ}
    (hU : Measurable[F s] U) :
    Measurable[F t] (fun ω => U ω * (B t ω j - B s ω j)) := by
  exact (hU.mono (F.mono hst) le_rfl).mul
    (((measurable_pi_apply j).comp (hB.adapted t)).sub
      (((measurable_pi_apply j).comp (hB.adapted s)).mono (F.mono hst) le_rfl))

lemma itoSource_disjoint_random_increment_orthogonal
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t u v : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (j : Fin d)
    {U V : Ω → ℝ} (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F u] V) (hV2 : MemLp V 2 P) :
    Integrable (fun ω => (U ω * (B t ω j - B s ω j)) *
      (V ω * (B v ω j - B u ω j))) P ∧
    (∫ ω, (U ω * (B t ω j - B s ω j)) *
      (V ω * (B v ω j - B u ω j)) ∂P) = 0 := by
  refine ⟨(itoSource_random_increment_memLp hB hst j hU hU2).integrable_mul
    (itoSource_random_increment_memLp hB huv j hV hV2), ?_⟩
  let Q := fun ω => (U ω * (B t ω j - B s ω j)) * V ω
  have hQ : Measurable[F u] Q :=
    ((itoSource_random_increment_measurable_at_right hB hst j hU).mono (F.mono htu) le_rfl).mul hV
  have hi := itoSource_coefficient_increment_indep hB huv j hQ
  have hf := hi.integral_fun_mul_eq_mul_integral
    (hQ.mono (F.le u) le_rfl).aestronglyMeasurable
    (hB.coordinate_increment_memLp u v huv j).aestronglyMeasurable
  have hmean : (∫ ω, B v ω j - B u ω j ∂P) = 0 := by
    rw [(hB.coordinate_increment_law u v huv j).integral_eq, integral_id_gaussianReal]
  rw [hmean, mul_zero] at hf
  convert hf using 1
  congr 1
  funext ω
  dsimp [Q]
  ring

/-- The shared-interval covariance of two actual past coefficients. Only
L2 membership of each coefficient is needed; no fourth moments appear. -/
lemma itoSource_same_interval_covariance
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    (∫ ω, (U ω * (B t ω j - B s ω j)) *
      (V ω * (B t ω j - B s ω j)) ∂P) =
        ((t : ℝ) - (s : ℝ)) * ∫ ω, U ω * V ω ∂P := by
  have hi := (itoSource_coefficient_increment_indep hB hst j (hU.mul hV)).comp
    measurable_id (measurable_id.pow_const 2)
  have hf := hi.integral_fun_mul_eq_mul_integral
    ((hU.mul hV).mono (F.le s) le_rfl).aestronglyMeasurable
    (hB.coordinate_increment_memLp s t hst j).integrable_sq.aestronglyMeasurable
  have hmean : (∫ ω, (B t ω j - B s ω j)^2 ∂P) = (t : ℝ) - (s : ℝ) := by
    simpa only [pow_two, ite_true, mul_one] using hB.increment_product_mean s t hst j j
  simp only [Function.comp_apply, id_eq, Pi.mul_apply] at hf
  rw [hmean] at hf
  convert hf using 1
  · congr 1
    funext ω
    ring
  · ring

end
end ProSto.Brownian
