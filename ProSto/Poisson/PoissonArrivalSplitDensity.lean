import ProSto.Poisson.PoissonArrivalConditionalDensityRatio
import ProSto.Poisson.PoissonDensityChangeOfCoordinates

/-! Actual joint law of the next arrival and the preceding arrival vector,
derived from original waiting times by the printed coordinate split. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_arrival_split_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P.map (fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
      fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
        (fun p => ENNReal.ofReal (if 0 < p.1 then poissonArrivalGammaDensity rate n p.1 else 0) *
          poissonUniformOrderDensity n p.1 p.2) := by
  have hvec : Measurable (fun ω (i : Fin (n+1)) =>
      sourcePoissonArrival (fun k => E k ω) (i.val+1)) :=
    Measurable.of_eval fun i => (measurable_sourcePoissonArrival (i.val+1)).comp
      (Measurable.of_eval hE)
  have he := congrArg (fun μ : Measure (Fin (n+1) → ℝ) => μ.map (poissonArrivalSplitEquiv n))
    (sourcePoisson_arrival_vector_has_ordered_density P E hE rate hr hlaw hind n)
  rw [Measure.map_map (poissonArrivalSplitEquiv n).measurable hvec,
    poisson_density_change_of_coordinates _ _ _ (poissonArrivalSplitEquiv_preserves_volume n)
      _ (poissonArrivalOrderedDensity_measurable rate n)] at he
  have hfun : (poissonArrivalSplitEquiv n) ∘
      (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      (fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
        fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))) := by
    funext ω
    simp [poissonArrivalSplitEquiv, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
      ]
    funext i
    rfl
  rw [hfun] at he
  rw [he]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun ⟨t, w⟩ => by
    dsimp only
    rw [poissonArrivalSplitEquiv_inverse]
    exact (poisson_arrival_conditional_density_ratio rate hr n t w).symm

end ProSto.Poisson
