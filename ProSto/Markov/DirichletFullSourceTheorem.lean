import ProSto.Markov.DirichletSourceExistence
import ProSto.Markov.DirichletSourceUniqueness

/-! Full original `dirich`: actual Kakutani expectation, literal outer
boundary, source first-step existence and generator/Doob/DCT uniqueness. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The literal boundary and harmonic equations on the finite source closure.
The zero extension is harmless on D by `sourceDirichlet_row_integral_congr`. -/
def sourceDirichletSolution (K : E → E → ℝ≥0∞) (D : Set E)
    (g : sourceOuterBoundary K D → ℝ) (f : ↥(D ∪ sourceOuterBoundary K D) → ℝ) : Prop :=
  (∀ y : sourceOuterBoundary K D, f ⟨y,Or.inr y.prop⟩=g y) ∧
  (∀ (y : E) (hy : y∈D),
    (∫ z,sourceDirichletExtend (D ∪ sourceOuterBoundary K D) f z ∂transitionRowMeasure K y) =
      f ⟨y,Or.inl hy⟩)

/-- Every candidate solution equals the actual first-hit expectation. Its
finite-domain bound, generator martingale and AE pre-exit identity are derived. -/
theorem sourceDirichletSolution_eq_kakutani (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hexit : ∀ x∈D ∪ sourceOuterBoundary K D,
      ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
        sourcePathFirstHit (sourceOuterBoundary K D) ω≠⊤)
    (g : sourceOuterBoundary K D → ℝ) (f : ↥(D ∪ sourceOuterBoundary K D) → ℝ)
    (hf : sourceDirichletSolution K D g f) (x : ↥(D ∪ sourceOuterBoundary K D)) :
    f x=sourceKakutaniFunction K hrow (sourceOuterBoundary K D) g x := by
  classical
  let S := absorptionSourceProcess K hrow x
  let A := D ∪ sourceOuterBoundary K D
  let fext := sourceDirichletExtend A f
  obtain ⟨C,hC,hb⟩ := sourceDirichletExtend_bounded A (hD.union hB) f
  have hh (y : E) (hy : y∈D) : sourceMarkovTransitionAverage S fext y=fext y := by
    change (∫ z,sourceDirichletExtend A f z ∂transitionRowMeasure K y)=sourceDirichletExtend A f y
    rw [hf.2 y hy]
    simp [sourceDirichletExtend,A,hy]
  have h := sourceMarkovProcess_bounded_harmonic_exit_expectation S D x x.prop rfl fext C hb hh
    (hexit x x.prop)
  have he : stoppedValue (fun n ω => fext (ω n)) (sourcePathFirstHit (sourceOuterBoundary K D))
      =ᵐ[homogeneousMarkovPathMeasure K hrow x] sourceDirichletExitPayoff (sourceOuterBoundary K D) g := by
    filter_upwards [hexit x x.prop] with ω hω
    cases ht : sourcePathFirstHit (sourceOuterBoundary K D) ω with
    | top => exact (hω ht).elim
    | coe t =>
      have htB := ((sourcePathFirstHit_eq_coe_iff _ ω t).mp ht).1
      rw [sourceDirichletExitPayoff_of_firstHit _ g ω t ht]
      simp only [stoppedValue,ht]
      change sourceDirichletExtend A f (ω t)=g ⟨ω t,htB⟩
      rw [sourceDirichletExtend]
      simp only [show ω t∈A from Or.inr htB,dite_eq_left]
      exact hf.1 ⟨ω t,htB⟩
  have hx : fext x=f x := by simp [fext,sourceDirichletExtend]
  have hi := h.2
  change (∫ ω,stoppedValue (fun n ω => fext (ω n)) (sourcePathFirstHit (sourceOuterBoundary K D)) ω
    ∂homogeneousMarkovPathMeasure K hrow x)=fext x at hi
  rw [integral_congr_ae he,hx] at hi
  exact hi.symm

/-- All original source hypotheses, with no pointwise good-path, target
martingale, first-step or exit-law contract added. -/
theorem dirich_full_source_theorem (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (D : Set E) (hD : D.Finite) (_hDn : D.Nonempty)
    (hB : (sourceOuterBoundary K D).Finite) (_hBn : (sourceOuterBoundary K D).Nonempty)
    (hexit : ∀ x∈D ∪ sourceOuterBoundary K D,
      ∀ᵐ ω ∂homogeneousMarkovPathMeasure K hrow x,
        sourcePathFirstHit (sourceOuterBoundary K D) ω≠⊤)
    (g : sourceOuterBoundary K D → ℝ) :
    let f : ↥(D ∪ sourceOuterBoundary K D) → ℝ :=
      fun x => sourceKakutaniFunction K hrow (sourceOuterBoundary K D) g x
    sourceDirichletSolution K D g f ∧
      ∀ q : ↥(D ∪ sourceOuterBoundary K D) → ℝ, sourceDirichletSolution K D g q → q=f := by
  classical
  let f : ↥(D ∪ sourceOuterBoundary K D) → ℝ :=
    fun x => sourceKakutaniFunction K hrow (sourceOuterBoundary K D) g x
  have hf : sourceDirichletSolution K D g f := by
    constructor
    · intro y
      exact sourceKakutaniFunction_boundary K hrow _ g y
    · intro y hy
      have he := sourceDirichlet_row_integral_congr K D y hy
        (sourceDirichletExtend (D ∪ sourceOuterBoundary K D) f)
        (sourceKakutaniFunction K hrow (sourceOuterBoundary K D) g)
        (by intro z hz; simp [sourceDirichletExtend,hz,f])
      rw [he]
      exact (sourceKakutaniFunction_firstStep K hrow _ hB g y (fun h => h.1 hy)).symm
  refine ⟨hf,?_⟩
  intro q hq
  funext x
  exact sourceDirichletSolution_eq_kakutani K hrow D hD hB hexit g q hq x

/-- The expectation formula holds for any original primitive chain with the
same point initial law and kernel, on its original measurable sample space. -/
theorem sourceKakutaniFunction_original_space
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ≥0∞) (hrow : ∀ x,∑' y,K x y=1)
    (F : Set E) (g : F → ℝ) (x : E)
    (hν : S.initialLaw=constructCmPointInitialLaw x) (hK : S.transition=K) :
    sourceKakutaniFunction K hrow F g x =
      ∫ ω,sourceDirichletExitPayoff F g (S.trajectory ω) ∂S.measure := by
  have hlaw := sourceMarkovProcess_map_eq_homogeneousMarkovPathMeasure S K hrow x hν hK
  unfold sourceKakutaniFunction
  rw [← hlaw,integral_map S.measurable_trajectory.aemeasurable
    (measurable_sourceDirichletExitPayoff F g).aestronglyMeasurable]

omit [MeasurableSingletonClass E] [Countable E] in
/-- The displayed generator equation Lf=0 is the source row equation. -/
theorem sourceDirichletSolution_generator_zero (K : E → E → ℝ≥0∞) (D : Set E)
    (g : sourceOuterBoundary K D → ℝ) (f : ↥(D ∪ sourceOuterBoundary K D) → ℝ)
    (hf : sourceDirichletSolution K D g f) (x : E) (hx : x∈D) :
    (∫ y,sourceDirichletExtend (D ∪ sourceOuterBoundary K D) f y ∂transitionRowMeasure K x)
      - sourceDirichletExtend (D ∪ sourceOuterBoundary K D) f x=0 := by
  rw [hf.2 x hx]
  simp [sourceDirichletExtend,hx]

end ProSto.Markov
