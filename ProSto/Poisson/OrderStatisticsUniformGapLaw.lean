import ProSto.Poisson.OrderStatisticsUniformGapIntegral
import Mathlib.MeasureTheory.Group.Prod

/-! The actual gap law on the original sample space. The closed support
convention printed in the archive is obtained by null-endpoint equality. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniformGapDensity_measurable (n : ℕ) :
    Measurable (orderStatisticsUniformGapDensity n) := by
  unfold orderStatisticsUniformGapDensity
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem orderStatisticsUniform_gap_density (a b : ℕ) :
    (volume.withDensity (orderStatisticsUniformAdjacentDensity a b)).map
      (fun p : ℝ × ℝ => p.2-p.1) =
    volume.withDensity (orderStatisticsUniformGapDensity (a+(b+2))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : ℝ × ℝ => p.2-p.1) := by fun_prop
  have hmf : Measurable (fun p : ℝ × ℝ => f (p.2-p.1)) := hf.comp hm
  rw [lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul volume (orderStatisticsUniformAdjacentDensity_measurable a b)
      hmf,
    lintegral_withDensity_eq_lintegral_mul volume (orderStatisticsUniformGapDensity_measurable _) hf]
  let F : (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    orderStatisticsUniformAdjacentDensity a b p * f (p.2-p.1)
  have hF : Measurable F := (orderStatisticsUniformAdjacentDensity_measurable a b).mul
    (hf.comp (measurable_snd.sub measurable_fst))
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.2,p.2+p.1)) volume volume := by
    change MeasurePreserving (fun p : ℝ × ℝ => (p.2,p.2+p.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
    simpa [Function.comp_def,add_comm] using
      (measurePreserving_prod_add_right (volume : Measure ℝ) volume).comp
        (Measure.measurePreserving_swap (μ := volume) (ν := volume))
  change (∫⁻ p, F p ∂volume) = _
  rw [← hmp.lintegral_comp hF]
  change (∫⁻ p, F (p.2,p.2+p.1) ∂((volume : Measure ℝ).prod volume)) = _
  have hG : Measurable (fun p : ℝ × ℝ => F (p.2,p.2+p.1)) := by fun_prop
  rw [lintegral_prod (fun p : ℝ × ℝ => F (p.2,p.2+p.1)) hG.aemeasurable]
  apply lintegral_congr
  intro w
  simp only [F,add_sub_cancel_left,Pi.mul_apply]
  have hpair : Measurable (fun x : ℝ => (x,x+w)) := by fun_prop
  have hD : Measurable (fun x : ℝ => orderStatisticsUniformAdjacentDensity a b (x,x+w)) :=
    (orderStatisticsUniformAdjacentDensity_measurable a b).comp hpair
  rw [lintegral_mul_const _ hD,orderStatisticsUniform_gap_slice]

def orderStatisticsUniformGapClosedDensity (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Icc (0 : ℝ) 1).indicator (fun w => (n : ℝ≥0∞)*(ENNReal.ofReal (1-w))^(n-1))

theorem orderStatisticsUniform_gap_closed_density (n : ℕ) :
    volume.withDensity (orderStatisticsUniformGapDensity n) =
      volume.withDensity (orderStatisticsUniformGapClosedDensity n) := by
  apply withDensity_congr_ae
  filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with w hw
  simp only [orderStatisticsUniformGapDensity,orderStatisticsUniformGapClosedDensity,
    Set.indicator_apply,hw]

theorem orderStatisticsUniform_original_gap_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b : ℕ)
    (X : Fin (a+(b+2)) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    HasLaw (fun ω => (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).2 -
      (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).1)
      (volume.withDensity (orderStatisticsUniformGapClosedDensity (a+(b+2)))) P := by
  have h := orderStatisticsUniform_original_adjacent_density P a b X hi hl
  have hm : Measurable (fun p : ℝ × ℝ => p.2-p.1) := by fun_prop
  refine ⟨hm.comp_aemeasurable h.aemeasurable,?_⟩
  change P.map ((fun p : ℝ × ℝ => p.2-p.1) ∘
    (fun ω => orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h.aemeasurable,h.map_eq,
    orderStatisticsUniform_gap_density,orderStatisticsUniform_gap_closed_density]

end ProSto.Poisson
