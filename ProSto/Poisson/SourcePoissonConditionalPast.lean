import ProSto.Poisson.SourcePoissonArbitraryIidLaw

/-! The elementary conditioning step in `pps-markov-faible`. Conditioning on
an event measurable in the past leaves an independent future law unchanged.
The raw restricted-law identity also covers null conditioning events. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

/-- Unnormalized future-law identity valid for every past event, including null events. -/
theorem sourcePoisson_independent_restricted_law
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) (f : Ω → A) (g : Ω → B) (hf : Measurable f) (_hg : Measurable g)
    (hi : IndepFun f g P) (H : Set B) (hH : MeasurableSet H) :
    (P.restrict (g ⁻¹' H)).map f = P (g ⁻¹' H) • P.map f := by
  ext D hD
  rw [Measure.map_apply hf hD, Measure.restrict_apply (hD.preimage hf),
    Measure.smul_apply, Measure.map_apply hf hD]
  simpa only [smul_eq_mul, mul_comm] using
    hi.measure_inter_preimage_eq_mul D H hD hH

/-- The normalized conditional future law on a nonnull past event. -/
theorem sourcePoisson_independent_conditional_law
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → A) (g : Ω → B) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g P) (H : Set B) (hH : MeasurableSet H)
    (hpos : P (g ⁻¹' H) ≠ 0) :
    (cond P (g ⁻¹' H)).map f = P.map f := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul ((P (g ⁻¹' H))⁻¹) hf.aemeasurable,
    sourcePoisson_independent_restricted_law P f g hf hg hi H hH, smul_smul,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_smul]

/-- Independence of the future from the full past persists under conditioning
on a nonnull past event. No conditional independence premise is supplied. -/
theorem sourcePoisson_independent_conditional_past
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → A) (g : Ω → B) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g P) (H : Set B) (hH : MeasurableSet H)
    (hpos : P (g ⁻¹' H) ≠ 0) :
    IndepFun f g (cond P (g ⁻¹' H)) := by
  have hl := sourcePoisson_independent_conditional_law P f g hf hg hi H hH hpos
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  have hfuture : cond P (g ⁻¹' H) (f ⁻¹' U) = P (f ⁻¹' U) := by
    rw [← Measure.map_apply hf hU, hl, Measure.map_apply hf hU]
  have hfactor : P (g ⁻¹' H ∩ (f ⁻¹' U ∩ g ⁻¹' V)) =
      P (f ⁻¹' U) * P (g ⁻¹' H ∩ g ⁻¹' V) := by
    have h := hi.measure_inter_preimage_eq_mul U (H ∩ V) hU (hH.inter hV)
    simpa only [Set.preimage_inter, Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using h
  rw [hfuture, cond_apply' ((hU.preimage hf).inter (hV.preimage hg)), hfactor,
    cond_apply' (hV.preimage hg)]
  ac_rfl

end ProSto.Poisson
