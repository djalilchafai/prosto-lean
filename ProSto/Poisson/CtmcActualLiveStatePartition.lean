import ProSto.Poisson.CtmcOriginalConstruction

/-! Live jump prefixes are the disjoint countable union of their finite
state histories. This turns the fixed-state generator formula into a joint
marked-prefix law without a path-law assumption. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {E : Type*}

def sourceCtmcExtendRunStates (d : E) {r : ℕ} (v : Fin (r+1) → E) (j : ℕ) : E :=
  if h : j < r+1 then v ⟨j,h⟩ else d

theorem sourceCtmc_live_eq_union_state_prefix (d : E) (r : ℕ) :
    {z : ℕ → E | sourceCtmcEmbeddedIndex z r ≠ ⊤} =
      ⋃ v : Fin (r+1) → E, sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r := by
  ext z
  constructor
  · intro hr
    have hf (j : ℕ) (hj : j ≤ r) : sourceCtmcEmbeddedIndex z j ≠ ⊤ := by
      intro he
      have hle := sourceCtmcEmbeddedIndex_monotone z hj
      rw [he] at hle
      exact hr (top_le_iff.mp hle)
    let v : Fin (r+1) → E := fun j => z ((sourceCtmcEmbeddedIndex z j.val).untopD 0)
    apply mem_iUnion.mpr
    refine ⟨v,fun j hj => ?_⟩
    cases hU : sourceCtmcEmbeddedIndex z j with
    | top => exact (hf j hj hU).elim
    | coe u =>
      refine ⟨u,rfl,?_⟩
      simp only [sourceCtmcExtendRunStates,dite_eq_left (show j < r+1 by omega)]
      dsimp only [v]
      rw [hU]
      rfl
  · intro h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    obtain ⟨u,hu,_⟩ := hv r le_rfl
    change sourceCtmcEmbeddedIndex z r ≠ ⊤
    rw [hu]
    exact WithTop.coe_ne_top

theorem sourceCtmc_state_prefix_atoms_disjoint (d : E) (r : ℕ) :
    Pairwise (Function.onFun Disjoint (fun v : Fin (r+1) → E =>
      sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r)) := by
  intro v w hvw
  change Disjoint (sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r)
    (sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d w) r)
  rw [Set.disjoint_left]
  intro z hv hw
  apply hvw
  funext j
  obtain ⟨u,hu,hv⟩ := hv j.val (by omega)
  obtain ⟨t,ht,hw⟩ := hw j.val (by omega)
  have hut : u = t := WithTop.coe_injective (hu.symm.trans ht)
  simp only [sourceCtmcExtendRunStates,dite_eq_left j.isLt] at hv hw
  change z u = v j at hv
  change z t = w j at hw
  exact (hv.symm.trans (congrArg z hut)).trans hw

variable {Ω : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Joint marked-prefix subprobability law on the live event, as a common
formula in the initial law and generator. The cemetery tail is retained by
its complement, not replaced by a finite-jump assumption. -/
theorem sourceCtmc_actual_live_marked_prefix_formula (C : SourceCtmcOriginalConstruction Ω E)
    (d : E) (r : ℕ) :
    (C.chain.measure.restrict {ω | sourceCtmcEmbeddedIndex (C.chain.trajectory ω) r ≠ ⊤}).map
      (sourceCtmcKilledPrefix r ∘ C.marks) =
      Measure.sum (fun v : Fin (r+1) → E =>
        (sourceCtmcGeneratorPrefixLaw C.chain.initialLaw C.generator (sourceCtmcExtendRunStates d v) r).map
          (sourceCtmcPrefixFromDurations (sourceCtmcExtendRunStates d v) r)) := by
  have hu : {ω | sourceCtmcEmbeddedIndex (C.chain.trajectory ω) r ≠ ⊤} =
      ⋃ v : Fin (r+1) → E, C.chain.trajectory ⁻¹'
        sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r := by
    change C.chain.trajectory ⁻¹' {z | sourceCtmcEmbeddedIndex z r ≠ ⊤} = _
    rw [sourceCtmc_live_eq_union_state_prefix d r,Set.preimage_iUnion]
  have hd : Pairwise (Function.onFun Disjoint (fun v : Fin (r+1) → E => C.chain.trajectory ⁻¹'
      sourceCtmcFiniteJumpStateEvent (sourceCtmcExtendRunStates d v) r)) := by
    intro v w hvw
    rw [Function.onFun,Set.disjoint_left]
    exact fun _ hv hw => Set.disjoint_left.mp (sourceCtmc_state_prefix_atoms_disjoint d r hvw) hv hw
  rw [hu,Measure.restrict_iUnion hd (fun v => sourceCtmcFiniteJumpStateEvent_measurable C.chain _ r),
    Measure.map_sum ((sourceCtmcKilledPrefix_measurable r).comp C.marks_measurable).aemeasurable]
  congr 1
  funext v
  exact sourceCtmc_actual_marked_prefix_on_states C.chain C.waits C.measurable_waits C.rate C.rate_pos
    C.wait_law C.independent_waits C.independent_chain_waits C.nonexplosion _ r

end ProSto.Poisson
