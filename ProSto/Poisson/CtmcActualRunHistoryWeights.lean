import ProSto.Poisson.CtmcActualRunHistory

/-! Joint run-count and jump-state cylinder weights from the source Markov
property. This is a genuine history law, rather than a per-jump marginal. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcRunAtom_mass_succ (S : SourceMarkovProcess Ω E)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) (hxy : x (r+1) ≠ x r) :
    S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m (r+1)) =
      S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) *
        (S.transition (x r) (x r) ^ m r * S.transition (x r) (x (r+1))) := by
  let u := sourceCtmcRunBoundary m r
  let B : Set Ω := S.trajectory ⁻¹' sourceCtmcRunAtom x m r
  let T : Ω → WithTop ℕ := fun _ => (u : WithTop ℕ)
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T := isStoppingTime_const _ u
  have hB : MeasurableSet[hT.measurableSpace] B := by
    rw [IsStoppingTime.measurableSpace_const]
    exact sourceCtmcRunAtom_measurable_at_boundary S x m r
  have hH : generalPathStoppedAtEndpoint S.trajectory T B (x r) = B := by
    ext ω
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h,mem_iUnion.mpr ⟨u,rfl,?_⟩⟩
      exact (h r le_rfl).2
  have hraw := sourceMarkov_unnormalized_stopped_image S T hT (x r) B hB
  rw [hH] at hraw
  let C := sourceCtmcFirstExitAtom (x r) (x (r+1)) (m r)
  have hC : MeasurableSet C := sourceCtmcFirstExitAtom_measurable _ _ hxy _
  have hm := congrArg (fun μ : Measure (ℕ → E) => μ C) hraw
  have hshift : generalPathRandomTimeShift S.trajectory T (x r) = fun ω i => S.trajectory ω (u+i) := rfl
  rw [Measure.map_apply
    (measurable_generalPathRandomTimeShift S.trajectory (sourceMarkovProcess_coordinate_measurable S) T hT (x r)) hC,
    Measure.restrict_apply (hC.preimage (measurable_generalPathRandomTimeShift S.trajectory
      (sourceMarkovProcess_coordinate_measurable S) T hT (x r))), Measure.smul_apply,smul_eq_mul] at hm
  have hmass : (canonicalSourceLawFrom S.transition S.transition_row_sum (x r)).measure C =
      S.transition (x r) (x r) ^ m r * S.transition (x r) (x (r+1)) := by
    rw [sourceCtmcFirstExitAtom_measure _ _ _ hxy]
    simp [canonicalSourceLawFrom,canonicalSourceLaw]
  rw [hmass,hshift] at hm
  rw [sourceCtmcRunAtom_succ]
  change S.measure (B ∩ (fun ω i => S.trajectory ω (u+i)) ⁻¹' C) = _
  rw [Set.inter_comm]
  exact hm

theorem sourceCtmcRunAtom_mass (S : SourceMarkovProcess Ω E)
    (x : ℕ → E) (m : ℕ → ℕ) (r : ℕ) (hxy : ∀ j, j < r → x (j+1) ≠ x j) :
    S.measure (S.trajectory ⁻¹' sourceCtmcRunAtom x m r) =
      S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
        (S.transition (x j) (x j) ^ m j * S.transition (x j) (x (j+1))) := by
  induction r with
  | zero =>
    rw [sourceCtmcRunAtom_zero]
    change S.measure {ω | S.trajectory ω 0 = x 0} = _
    simpa using S.initial_atom (x 0)
  | succ r ih =>
    rw [sourceCtmcRunAtom_mass_succ S x m r (hxy r (by omega)),ih (fun j hj => hxy j (by omega)),
      Finset.prod_range_succ,mul_assoc]

end ProSto.Poisson
