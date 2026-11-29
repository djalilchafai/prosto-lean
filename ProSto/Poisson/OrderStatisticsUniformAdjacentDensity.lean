import ProSto.Poisson.OrderStatisticsUniformSliceIntegral

/-! The actual adjacent-order marginal density, obtained by integrating
out both sorted blocks. The factorial quotients are ENNReal quotients of
finite positive integers; neither a beta law nor a target marginal law is
assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformAdjacentDensity (a b : ℕ) : (ℝ × ℝ) → ℝ≥0∞ :=
  orderStatisticsUniformPairSupport.indicator (fun p =>
    ((a+(b+2)).factorial : ℝ≥0∞) *
      ((ENNReal.ofReal p.1)^a / (a.factorial : ℝ≥0∞)) *
      ((ENNReal.ofReal (1-p.2))^b / (b.factorial : ℝ≥0∞)))

theorem orderStatisticsUniformAdjacentDensity_measurable (a b : ℕ) :
    Measurable (orderStatisticsUniformAdjacentDensity a b) := by
  unfold orderStatisticsUniformAdjacentDensity
  apply Measurable.indicator _ orderStatisticsUniformPairSupport_measurable
  fun_prop

theorem orderStatisticsUniformAdjacentDensity_volume_formula (a b : ℕ) (p : ℝ × ℝ) :
    orderStatisticsUniformAdjacentDensity a b p =
    orderStatisticsUniformPairSupport.indicator (fun p =>
      ((a+(b+2)).factorial : ℝ≥0∞) *
        volume (orderStatisticsUniformIntervalSimplex a 0 p.1) *
        volume (orderStatisticsUniformIntervalSimplex b p.2 1)) p := by
  classical
  by_cases hp : p ∈ orderStatisticsUniformPairSupport
  · rw [orderStatisticsUniformAdjacentDensity,Set.indicator_of_mem hp,Set.indicator_of_mem hp,
      orderStatisticsUniform_interval_simplex_volume a 0 p.1 hp.1,
      orderStatisticsUniform_interval_simplex_volume b p.2 1 hp.2.2]
    simp only [sub_zero]
  · simp only [orderStatisticsUniformAdjacentDensity,Set.indicator_of_notMem hp]

theorem orderStatisticsUniform_sort_law_unit_restrict (n : ℕ) :
    poissonUniformOrderStatisticLaw n 1 =
      (n.factorial : ℝ≥0∞) • volume.restrict (poissonUniformSimplex n 1) := by
  rw [poisson_uniform_order_statistic_density n 1 (by norm_num),poissonUniformOrderDensity,
    withDensity_indicator (poissonUniformSimplex_measurable n 1),withDensity_const]
  simp

theorem orderStatisticsUniform_adjacent_density (a b : ℕ) :
    (poissonUniformOrderStatisticLaw (a+(b+2)) 1).map
        (orderStatisticsUniformAdjacent a b) =
      volume.withDensity (orderStatisticsUniformAdjacentDensity a b) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (orderStatisticsUniformAdjacent_measurable a b),
    orderStatisticsUniform_sort_law_unit_restrict,lintegral_smul_measure]
  rw [← lintegral_indicator (poissonUniformSimplex_measurable _ _),
    orderStatisticsUniform_slice_integral a b f hf]
  rw [lintegral_withDensity_eq_lintegral_mul volume
    (orderStatisticsUniformAdjacentDensity_measurable a b) hf]
  change ((a+(b+2)).factorial : ℝ≥0∞) * _ = _
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply]
  rw [orderStatisticsUniformAdjacentDensity_volume_formula]
  by_cases hp : p ∈ orderStatisticsUniformPairSupport
  · simp only [Set.indicator_of_mem hp,Pi.mul_apply]
    ac_rfl
  · simp only [Set.indicator_of_notMem hp,Pi.mul_apply,mul_zero,zero_mul]

theorem orderStatisticsUniform_original_adjacent_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b : ℕ)
    (X : Fin (a+(b+2)) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    HasLaw (fun ω => orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω))
      (volume.withDensity (orderStatisticsUniformAdjacentDensity a b)) P := by
  have h := orderStatisticsUniform_original_joint_law P X hi hl
  refine ⟨(orderStatisticsUniformAdjacent_measurable a b).comp_aemeasurable h.aemeasurable,?_⟩
  change P.map (orderStatisticsUniformAdjacent a b ∘ orderStatisticsUniform X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (orderStatisticsUniformAdjacent_measurable a b).aemeasurable h.aemeasurable,h.map_eq]
  exact orderStatisticsUniform_adjacent_density a b

end ProSto.Poisson
