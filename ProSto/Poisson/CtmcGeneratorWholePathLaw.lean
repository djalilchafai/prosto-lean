import ProSto.Poisson.CtmcActualWholePathReconstruction

/-! The final whole-path clause of carac-L. Both constructions retain their
original processes and independent global-step arrays; equality is a law
statement on the entire time-indexed path space, without a coupling premise. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The original initial distribution makes the state space nonempty. -/
theorem sourceCtmcOriginalConstruction_state_nonempty (C : SourceCtmcOriginalConstruction Ω E) : Nonempty E := by
  by_contra h
  letI : IsEmpty E := not_nonempty_iff.mp h
  have hs := C.chain.initialLaw_sum
  simpa using hs

/-- Full trajectory law depends on (lambda,P) only through Q, with the
initial law fixed as in the source's original construction. -/
theorem carac_L_whole_path_law_only_generator
    (C : SourceCtmcOriginalConstruction Ω E) (D : SourceCtmcOriginalConstruction Ω' E)
    (hν : C.chain.initialLaw = D.chain.initialLaw) (hQ : C.generator = D.generator) :
    C.chain.measure.map C.path = D.chain.measure.map D.path := by
  obtain ⟨d⟩ := sourceCtmcOriginalConstruction_state_nonempty C
  have hC := sourceCtmc_actual_whole_path_reconstructed_ae C d
  have hD := sourceCtmc_actual_whole_path_reconstructed_ae D d
  rw [Measure.map_congr hC,Measure.map_congr hD]
  rw [← Measure.map_map (sourceCtmcReconstructPath_measurable d) C.marks_measurable,
    ← Measure.map_map (sourceCtmcReconstructPath_measurable d) D.marks_measurable,
    sourceCtmc_actual_marked_law_only_generator C D d hν hQ]

end ProSto.Poisson
