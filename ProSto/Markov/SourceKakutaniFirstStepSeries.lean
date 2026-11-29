import ProSto.Markov.SourceKakutaniDirichletClauses

/-! First-step proof of Kakutani's formula, French Markov lines 1471–1480. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The signed payoff integral on each first-step fiber equals its transition
weight times the restarted expectation. This includes fibers of zero mass. -/
theorem kakutani_first_step_fiber (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (g : F → ℝ) {x : E} (hx : x ∉ F) (y : E) :
    (∫ ω in {ω : ℕ → E | ω 1 = y}, sourceDirichletExitPayoff F g ω
      ∂homogeneousMarkovPathMeasure K hK x) =
      (K x y).toReal * sourceKakutaniFunction K hK F g y := by
  let S := absorptionSourceProcess K hK x
  let A := {ω : ℕ → E | ω 1 = y}
  let H := sourceDirichletExitPayoff F g
  have he : H =ᵐ[S.measure] fun ω => H (sourceMarkovTimeShift S 1 ω) := by
    filter_upwards [sourceMarkovProcess_initial_point_ae S x rfl] with ω hω
    change ω 0 = x at hω
    change H ω = H (fun n => ω (1+n))
    simpa only [H,Nat.add_comm] using
      sourceDirichletExitPayoff_shift F g ω (hω ▸ hx)
  have hm : Measurable (sourceMarkovTimeShift S 1) :=
    measurable_pi_iff.mpr fun n => sourceMarkovProcess_coordinate_measurable S (1+n)
  change (∫ ω in A, H ω ∂S.measure) = _
  rw [integral_congr_ae (ae_restrict_of_ae he), ← integral_map hm.aemeasurable
    (measurable_sourceDirichletExitPayoff F g).aestronglyMeasurable]
  change (∫ ω, H ω ∂(S.measure.restrict {ω | S.trajectory ω 1=y}).map (sourceMarkovTimeShift S 1)) = _
  rw [sourceDirichlet_firstStep_restricted_shift,integral_smul_measure]
  change ((homogeneousMarkovPathMeasure K hK x) A).toReal * _ = _
  rw [show homogeneousMarkovPathMeasure K hK x A = K x y from sourceDirichlet_firstStep_atom K hK x y]
  rfl

/-- The boundary and harmonic equations follow from the actual first-step
partition, including the two literal signed series in the displayed calculation. -/
theorem kakutani_first_step_series (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (D : Set E) (hB : (sourceOuterBoundary K D).Finite) (g : sourceOuterBoundary K D → ℝ) :
    let B := sourceOuterBoundary K D
    let f := sourceKakutaniFunction K hK B g
    sourceDirichletSolution K D g (fun z => f z) ∧
      (∀ x : B, f x = g x) ∧ ∀ x ∈ D,
      (∀ ω : ℕ → E, ω 0 = x → (0 : WithTop ℕ) < sourcePathFirstHit B ω) ∧
      (∫ y, f y ∂transitionRowMeasure K x) - f x = 0 ∧
      f x = ∑' y, ∫ ω in {ω : ℕ → E | ω 1=y}, sourceDirichletExitPayoff B g ω
        ∂homogeneousMarkovPathMeasure K hK x ∧
      (∑' y, ∫ ω in {ω : ℕ → E | ω 1=y}, sourceDirichletExitPayoff B g ω
        ∂homogeneousMarkovPathMeasure K hK x) = ∑' y, (K x y).toReal * f y ∧
      (∑' y, (K x y).toReal * f y) = ∫ y, f y ∂transitionRowMeasure K x := by
  intro B f
  have hb (x : B) : f x = g x := sourceKakutaniFunction_boundary K hK B g x
  have hav x (hx : x ∈ D) := sourceKakutaniFunction_firstStep K hK B hB g x (fun h => h.1 hx)
  refine ⟨⟨hb,fun x hx => ?_⟩,hb,fun x hx => ?_⟩
  · have hi := sourceDirichlet_row_integral_congr K D x hx
      (sourceDirichletExtend (D ∪ B) (fun z => f z)) f (by intro z hz; change z ∈ D ∪ B at hz; simp only [sourceDirichletExtend,hz,dite_true])
    exact hi.trans (hav x hx).symm
  · have hsum : (∑' y, (K x y).toReal * f y) = ∫ y, f y ∂transitionRowMeasure K x := by
      letI := transitionRowMeasure_isProbability K hK x
      apply Eq.symm
      apply integral_sum_dirac
      intro y
      rw [← source_transitionRowMeasure_singleton K x y]
      exact measure_ne_top _ _
    have hrow := fun y => kakutani_first_step_fiber K hK B g (x:=x) (fun h => h.1 hx) y
    refine ⟨?_,sub_eq_zero.mpr (hav x hx).symm,?_,tsum_congr hrow,hsum⟩
    · intro ω hω
      apply (sourcePathFirstHit_survival B ω 0).2
      simpa [hω] using (show x ∉ B from fun h => h.1 hx)
    · exact (hav x hx).trans (hsum.symm.trans (tsum_congr hrow).symm)

end ProSto.Markov
