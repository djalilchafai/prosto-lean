import ProSto.Poisson.PoissonStereographicArcMean
import ProSto.Poisson.PoissonStereographicArcLength
import ProSto.Poisson.PoissonStereographicExponentialArctan

/-! Genuine nonuniformity of the actual projected Poisson tops: two
arcs of equal genuine arclength have different expected point counts.
This is a spatial-intensity statement, not merely a statement about the
first ordered point's distribution. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def poissonStereographicCircleArcCount (w : ℕ → ℝ) (s t : ℝ) : ℕ :=
  {k : ℕ | poissonStereographicPoint (sourcePoissonArrival w (k+1)) ∈
    poissonStereographicCircleArc s t}.ncard

theorem poissonStereographicCircleArcCount_eq (w : ℕ → ℝ) (s t : ℝ) :
    poissonStereographicCircleArcCount w s t = poissonStereographicArcCount w s t := by
  unfold poissonStereographicCircleArcCount poissonStereographicArcCount
  congr 1
  ext k
  simp only [Set.mem_setOf_eq,poissonStereographicPoint_mem_arc,
    poissonStereographicArcHits,poissonStereographicAngle_strictMono.lt_iff_lt,
    poissonStereographicAngle_strictMono.le_iff_le]

theorem poissonStereographic_circle_arc_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ)) P ∧
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ) ∂P) = rate*(t-s) := by
  simpa only [poissonStereographicCircleArcCount_eq] using
    poissonStereographic_arc_mean P E hE rate hr hl hi s t hs hst

theorem poissonStereographic_equal_arcs_unequal_means {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P) :
    poissonStereographicArcLength 0 (1/3) = poissonStereographicArcLength 1 2 ∧
    Integrable (fun ω => (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ)) P ∧
    Integrable (fun ω => (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ)) P ∧
    (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ) ∂P) = rate/3 ∧
    (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ) ∂P) = rate ∧
    (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ) ∂P) <
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ) ∂P) := by
  have hA := poissonStereographic_circle_arc_mean P E hE rate hr hl hi 0 (1/3) (by norm_num) (by norm_num)
  have hB := poissonStereographic_circle_arc_mean P E hE rate hr hl hi 1 2 (by norm_num) (by norm_num)
  have hAm : (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ) ∂P) = rate/3 := by
    rw [hA.2]; ring
  have hBm : (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ) ∂P) = rate := by
    rw [hB.2]; ring
  refine ⟨poissonStereographic_actual_equal_arclength,hA.1,hB.1,hAm,hBm,?_⟩
  rw [hAm,hBm]
  linarith

theorem poissonStereographic_no_uniform_arclength_intensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P) :
    ¬ ∃ c : ℝ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ) ∂P) =
        c*poissonStereographicArcLength s t := by
  rintro ⟨c,hc⟩
  have h := poissonStereographic_equal_arcs_unequal_means P E hE rate hr hl hi
  have heq : (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ) ∂P) =
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ) ∂P) := by
    rw [hc 0 (1/3) (by norm_num) (by norm_num),hc 1 2 (by norm_num) (by norm_num),h.1]
  exact (ne_of_lt h.2.2.2.2.2) heq

end ProSto.Poisson
