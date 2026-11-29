import ProSto.Poisson.CtmcActualLiveStatePartition

/-! The entire actual marked jump sequence has a law depending only on its
initial law and Q, including the infinite cemetery tail after absorption. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_mark_law_live_formula (C : SourceCtmcOriginalConstruction Ω E) (d : E) (r : ℕ) :
    ((C.chain.measure.map C.marks).restrict (sourceCtmcKilledAlive r)).map (sourceCtmcKilledPrefix r) =
      Measure.sum (fun v : Fin (r+1) → E =>
        (sourceCtmcGeneratorPrefixLaw C.chain.initialLaw C.generator (sourceCtmcExtendRunStates d v) r).map
          (sourceCtmcPrefixFromDurations (sourceCtmcExtendRunStates d v) r)) := by
  rw [Measure.restrict_map C.marks_measurable (sourceCtmcKilledAlive_measurable r),
    Measure.map_map (sourceCtmcKilledPrefix_measurable r) C.marks_measurable]
  have he : C.marks ⁻¹' sourceCtmcKilledAlive r =
      {ω | sourceCtmcEmbeddedIndex (C.chain.trajectory ω) r ≠ ⊤} := by
    ext ω
    exact sourceCtmcActualMark_alive_iff C.chain C.waits r ω
  rw [he]
  exact sourceCtmc_actual_live_marked_prefix_formula C d r

theorem sourceCtmc_mark_law_initial_alive (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ z ∂C.chain.measure.map C.marks,z ∈ sourceCtmcKilledAlive 0 := by
  apply (ae_map_iff C.marks_measurable.aemeasurable (sourceCtmcKilledAlive_measurable 0)).mpr
  apply Filter.Eventually.of_forall
  intro ω
  apply (sourceCtmcActualMark_alive_iff C.chain C.waits 0 ω).mpr
  simp

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- A comparison of original constructions, not a coupling assumption:
both sample spaces may differ. Initial law is fixed as in the source. -/
theorem sourceCtmc_actual_marked_law_only_generator
    (C : SourceCtmcOriginalConstruction Ω E) (D : SourceCtmcOriginalConstruction Ω' E)
    (d : E) (hν : C.chain.initialLaw = D.chain.initialLaw) (hQ : C.generator = D.generator) :
    C.chain.measure.map C.marks = D.chain.measure.map D.marks := by
  letI := C.chain.probability
  letI := D.chain.probability
  apply sourceCtmc_killed_whole_law_unique _ _ (sourceCtmc_mark_law_initial_alive C)
    (sourceCtmc_mark_law_initial_alive D)
  intro r
  rw [sourceCtmc_mark_law_live_formula C d r,sourceCtmc_mark_law_live_formula D d r,hν,hQ]

end ProSto.Poisson
