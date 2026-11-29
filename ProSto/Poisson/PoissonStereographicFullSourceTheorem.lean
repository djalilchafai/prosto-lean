import ProSto.Poisson.PoissonStereographicNonuniformity

/-! The final geometric clauses of the mathematical archive,
`ch-poisson.tex:1203–1206`. Together with the separately frozen interval
source theorem (1188–1202), this supplies all mathematical clauses of the
archive. This module proves the actual circle identification and actual
nonuniform spatial intensity of the original projected Poisson tops;
it does not substitute a first-arrival-only statement for that assertion.
All positive/nonexplosive clock and counting interfaces are derived from
the original iid exponential waits. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Poisson

structure PoissonStereographicSourceConclusions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Ω → ℝ) (rate : ℝ) : Prop where
  circle_identification : Nonempty (Quot (AddCircle.EndpointIdent (1 : ℝ) 0) ≃ₜ Circle)
  inverse_projection_re : ∀ t : ℝ,
    (poissonStereographicPoint t : ℂ).re = (1-t^2)/(1+t^2)
  inverse_projection_im : ∀ t : ℝ,
    (poissonStereographicPoint t : ℂ).im = 2*t/(1+t^2)
  no_multiple_winding : Function.Injective poissonStereographicPoint
  upper_semicircle : ∀ t : ℝ, 0 ≤ t →
    0 ≤ poissonStereographicAngle t ∧ poissonStereographicAngle t < Real.pi
  actual_arclength : ∀ s t : ℝ, s ≤ t →
    poissonStereographicArcLength s t = poissonStereographicAngle t-poissonStereographicAngle s
  finite_arc_hits : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    {k : ℕ | poissonStereographicPoint (sourcePoissonArrival (fun i => E i ω) (k+1)) ∈
      poissonStereographicCircleArc s t}.Finite
  actual_arc_means : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Integrable (fun ω => (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ)) P ∧
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ) ∂P) = rate*(t-s)
  equal_arclength : poissonStereographicArcLength 0 (1/3) = poissonStereographicArcLength 1 2
  unequal_expected_counts :
    (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 0 (1/3) : ℝ) ∂P) <
      (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) 1 2 : ℝ) ∂P)
  nonuniform : ¬ ∃ c : ℝ, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    (∫ ω, (poissonStereographicCircleArcCount (fun i => E i ω) s t : ℝ) ∂P) =
      c*poissonStereographicArcLength s t

theorem poissonStereographic_full_source_theorem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hl : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P) :
    PoissonStereographicSourceConclusions P E rate := by
  refine ⟨⟨poissonStereographicIntervalCircle⟩,poissonStereographicPoint_re,
    poissonStereographicPoint_im,poissonStereographicPoint_injective,
    poissonStereographicAngle_upper,poissonStereographicArcLength_eq,?_,
    poissonStereographic_circle_arc_mean P E hE rate hr hl hi,
    poissonStereographic_actual_equal_arclength,
    (poissonStereographic_equal_arcs_unequal_means P E hE rate hr hl hi).2.2.2.2.2,
    poissonStereographic_no_uniform_arclength_intensity P E hE rate hr hl hi⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hl hi] with ω hw
  intro s t hs hst
  have he : {k : ℕ | poissonStereographicPoint (sourcePoissonArrival (fun i => E i ω) (k+1)) ∈
      poissonStereographicCircleArc s t} = poissonStereographicArcHits (fun i => E i ω) s t := by
    ext k
    simp only [Set.mem_setOf_eq,poissonStereographicPoint_mem_arc,
      poissonStereographicArcHits,poissonStereographicAngle_strictMono.lt_iff_lt,
      poissonStereographicAngle_strictMono.le_iff_le]
  rw [he]
  exact poissonStereographicArcHits_finite _ hw.1 hw.2 s t hs hst

theorem poissonStereographic_zero_arc (s : ℝ) : poissonStereographicCircleArc s s = ∅ := by
  ext z
  constructor
  · rintro ⟨u,hs,hu,_⟩
    exact (not_lt_of_ge hu) hs
  · simp

end ProSto.Poisson
