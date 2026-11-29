import ProSto.Poisson.PoissonArrivalConditionalDensityRatio

/-! Restricting the joint arrival density to the count bracket, as in
source `stato` (v). Boundary equalities are removed separately using the
actual continuous arrival laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonCountArrivalCut (n : ℕ) (t : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | t < p.1 ∧ ∀ i, p.2 i < t}

theorem poissonCountArrivalCut_measurable (n : ℕ) (t : ℝ) :
    MeasurableSet (poissonCountArrivalCut n t) := by
  change MeasurableSet ({p : ℝ × (Fin n → ℝ) | t < p.1} ∩ {p | ∀ i, p.2 i < t})
  apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
  simp only [← Set.iInter_ofPred]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const

theorem poisson_count_arrival_cut_density (rate : ℝ) (hr : 0 < rate) (n : ℕ)
    (t : ℝ) (ht : 0 < t) (u : ℝ) (w : Fin n → ℝ) :
    (poissonCountArrivalCut n t).indicator
      (fun p => ENNReal.ofReal (if 0 < p.1 then poissonArrivalGammaDensity rate n p.1 else 0) *
        poissonUniformOrderDensity n p.1 p.2) (u, w) =
      (Ioi t).indicator (exponentialPDF rate) u *
        (poissonUniformSimplex n t).indicator (fun _ => ENNReal.ofReal (rate^n)) w := by
  classical
  have hrw := poisson_arrival_conditional_density_ratio rate hr n u w
  have hc := poisson_arrival_snoc_cone n u w
  by_cases hu : t < u
  · by_cases hw : w ∈ poissonUniformSimplex n t
    · have hcut : (u,w) ∈ poissonCountArrivalCut n t := ⟨hu, fun i => (hw.2 i (mem_univ _)).2⟩
      have hwu : w ∈ poissonUniformSimplex n u := ⟨hw.1,
        fun i _ => ⟨(hw.2 i (mem_univ _)).1, ((hw.2 i (mem_univ _)).2).trans hu⟩⟩
      rw [Set.indicator_of_mem hcut, hrw, poissonArrivalOrderedDensity,
        ite_eq_left (hc.mpr ⟨ht.trans hu, hwu⟩), Fin.snoc_last,
        Set.indicator_of_mem (show u ∈ Ioi t from hu), Set.indicator_of_mem hw,
        exponentialPDF_of_nonneg (ht.trans hu).le,
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _))]
      congr 1
      rw [pow_succ]
      ring
    · rw [Set.indicator_of_notMem hw, mul_zero]
      by_cases hcut : (u,w) ∈ poissonCountArrivalCut n t
      · have hn : ¬ (0 < Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w u 0 ∧
            StrictMono (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w u)) := by
          intro h
          have hh := (hc.mp h).2
          exact hw ⟨hh.1, fun i _ => ⟨(hh.2 i (mem_univ _)).1, hcut.2 i⟩⟩
        rw [Set.indicator_of_mem hcut, hrw, poissonArrivalOrderedDensity, ite_eq_right hn]
      · exact Set.indicator_of_notMem hcut _
  · rw [Set.indicator_of_notMem (show u ∉ Ioi t from hu), zero_mul]
    exact Set.indicator_of_notMem (show (u,w) ∉ poissonCountArrivalCut n t from fun h => hu h.1) _

end ProSto.Poisson
