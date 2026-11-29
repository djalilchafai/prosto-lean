import ProSto.Poisson.OrderStatisticsUniformGapBias

/-! Interval portion of the commented archive `ch-poisson.tex:1188–1202`.
This is deliberately named the interval source theorem: the subsequent
circle and inverse-stereographic Poisson assertions at 1203–1206 are
separate obligations and are not claimed here.
The universal parameters `a,b` encode exactly `n=a+b+2` and the printed
one-based rank `i=a+1`, including both extreme adjacent pairs. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_printed_indices (n i : ℕ) (hn : 2 ≤ n)
    (hi0 : 1 ≤ i) (hin : i < n) :
    ∃ a b : ℕ, n = a+(b+2) ∧ i = a+1 := by
  exact ⟨i-1,n-i-1,by omega,by omega⟩

theorem orderStatisticsUniformAdjacentDensity_printed (a b : ℕ) (p : ℝ × ℝ) :
    orderStatisticsUniformAdjacentDensity a b p = ENNReal.ofReal
      (orderStatisticsUniformPairSupport.indicator (fun p =>
        (((a+(b+2)).factorial : ℝ) / ((a.factorial : ℝ)*(b.factorial : ℝ))) *
          p.1^a * (1-p.2)^b) p) := by
  classical
  by_cases hp : p ∈ orderStatisticsUniformPairSupport
  · have hx := hp.1
    have hy := hp.2.2
    have ha : (0 : ℝ) < (a.factorial : ℝ) := by positivity
    have hb : (0 : ℝ) < (b.factorial : ℝ) := by positivity
    rw [orderStatisticsUniformAdjacentDensity,Set.indicator_of_mem hp,Set.indicator_of_mem hp]
    rw [show (((a+(b+2)).factorial : ℝ)/((a.factorial : ℝ)*(b.factorial : ℝ)))*p.1^a*(1-p.2)^b =
        ((((a+(b+2)).factorial : ℝ)/(a.factorial : ℝ))/(b.factorial : ℝ))*p.1^a*(1-p.2)^b by ring]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos hb,ENNReal.ofReal_div_of_pos ha]
    simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_pow hx.le,
      ENNReal.ofReal_pow (show 0 ≤ 1-p.2 by linarith),div_eq_mul_inv]
    ac_rfl
  · simp only [orderStatisticsUniformAdjacentDensity,Set.indicator_of_notMem hp,ENNReal.ofReal_zero]

theorem orderStatisticsUniform_original_gap_nonuniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b : ℕ)
    (X : Fin (a+(b+2)) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    ¬ HasLaw (fun ω => (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).2 -
      (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).1)
      (poissonUniformIntervalLaw 1) P := by
  intro hbad
  have h := orderStatisticsUniform_original_gap_density P a b X hi hl
  have he := h.map_eq.symm.trans hbad.map_eq
  rw [← orderStatisticsUniform_gap_closed_density] at he
  exact orderStatisticsUniform_gap_nonuniform (a+(b+2)) (by omega) he

theorem orderStatisticsUniform_interval_source_theorem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b : ℕ)
    (X : Fin (a+(b+2)) → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonUniformIntervalLaw 1) P) :
    (∀ᵐ ω ∂P, StrictMono (orderStatisticsUniform X ω)) ∧
    HasLaw (fun ω => orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω))
      (volume.withDensity (orderStatisticsUniformAdjacentDensity a b)) P ∧
    HasLaw (fun ω => (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).2 -
      (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).1)
      (volume.withDensity (orderStatisticsUniformGapClosedDensity (a+(b+2)))) P ∧
    (¬ HasLaw (fun ω => (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).2 -
      (orderStatisticsUniformAdjacent a b (orderStatisticsUniform X ω)).1)
      (poissonUniformIntervalLaw 1) P) ∧
    (∀ m n : ℕ, 0 < m → m < n → ∀ w : ℝ, 0 < w → w < 1 →
      (orderStatisticsUniformGapMeasure m).real (Iic w) <
        (orderStatisticsUniformGapMeasure n).real (Iic w)) := by
  exact ⟨orderStatisticsUniform_original_strict P X hi hl,
    orderStatisticsUniform_original_adjacent_density P a b X hi hl,
    orderStatisticsUniform_original_gap_density P a b X hi hl,
    orderStatisticsUniform_original_gap_nonuniform P a b X hi hl,
    orderStatisticsUniform_gap_small_value_bias⟩

end ProSto.Poisson
