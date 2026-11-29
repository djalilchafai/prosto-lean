import ProSto.Markov.DirichletSourceExitPayoff
import ProSto.Markov.DirichletSourceFirstStepLaw

/-! Source `dirich`: first-step existence of the actual Kakutani function.
The source weak-Markov property is used on the actual first-step partition. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The source Kakutani function uses the actual IT path law and first entrance. -/
def sourceKakutaniFunction (K : E → E → ℝ≥0∞) (hrow : ∀ x,∑' y,K x y=1)
    (F : Set E) (g : F → ℝ) (x : E) : ℝ :=
  ∫ ω,sourceDirichletExitPayoff F g ω ∂homogeneousMarkovPathMeasure K hrow x

/-- Finite boundary data makes every actual payoff integrable, rather than
relying on the totalized Bochner integral of a nonintegrable variable. -/
theorem sourceKakutaniFunction_integrable (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (F : Set E) (hF : F.Finite) (g : F → ℝ) (x : E) :
    Integrable (sourceDirichletExitPayoff F g) (homogeneousMarkovPathMeasure K hrow x) := by
  obtain ⟨C,hC,hb⟩ := sourceDirichletExitPayoff_bounded F hF g
  exact (integrable_const C).mono' (measurable_sourceDirichletExitPayoff F g).aestronglyMeasurable
    (ae_of_all _ hb)

/-- The actual expectation inherits a finite global boundary-data bound. -/
theorem sourceKakutaniFunction_bounded (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (F : Set E) (hF : F.Finite) (g : F → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sourceKakutaniFunction K hrow F g x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := sourceDirichletExitPayoff_bounded F hF g
  refine ⟨C,hC,fun x => ?_⟩
  simpa [sourceKakutaniFunction] using
    norm_integral_le_of_norm_le_const (μ:=homogeneousMarkovPathMeasure K hrow x) (ae_of_all _ hb)

/-- The first-step state has the literal kernel row, derived from primitive
source finite-dimensional probabilities. -/
theorem sourceDirichlet_firstStep_atom (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (x y : E) :
    (homogeneousMarkovPathMeasure K hrow x) {ω | ω 1=y}=K x y := by
  classical
  have h := sourceMarkovProcess_marginal (absorptionSourceProcess K hrow x) 1 y
  simpa [absorptionSourceProcess,sourceMarkovProcess_of_trajectory_law,absorptionSourcePathLaw,
    constructCmPointInitialLaw,countableKernelPower,countableKernelComp,ite_mul] using h

/-- Correct boundary data, including first entrance at zero. -/
theorem sourceKakutaniFunction_boundary (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (F : Set E) (g : F → ℝ) (x : F) :
    sourceKakutaniFunction K hrow F g x = g x := by
  have hi := sourceMarkovProcess_initial_point_ae (absorptionSourceProcess K hrow x) x rfl
  have he : sourceDirichletExitPayoff F g =ᵐ[homogeneousMarkovPathMeasure K hrow x]
      fun _ => g x := by
    filter_upwards [hi] with ω hω
    change ω 0 = x at hω
    have hb : ω 0∈F := hω.symm ▸ x.prop
    rw [sourceDirichletExitPayoff_initial F g ω hb]
    congr 1
    exact Subtype.ext hω
  unfold sourceKakutaniFunction
  rw [integral_congr_ae he]
  simp

/-- The signed first-step expectation identity, with the true kernel weights. -/
theorem sourceKakutaniFunction_firstStep (K : E → E → ℝ≥0∞)
    (hrow : ∀ x,∑' y,K x y=1) (F : Set E) (hF : F.Finite) (g : F → ℝ)
    (x : E) (hx : x∉F) :
    sourceKakutaniFunction K hrow F g x =
      ∫ y,sourceKakutaniFunction K hrow F g y ∂transitionRowMeasure K x := by
  let S := absorptionSourceProcess K hrow x
  obtain ⟨C,hC,hb⟩ := sourceDirichletExitPayoff_bounded F hF g
  have hi := sourceMarkovProcess_initial_point_ae S x rfl
  have he : sourceDirichletExitPayoff F g =ᵐ[homogeneousMarkovPathMeasure K hrow x]
      fun ω => sourceDirichletExitPayoff F g (sourceMarkovTimeShift S 1 ω) := by
    filter_upwards [hi] with ω hω
    change ω 0=x at hω
    have hn : ω 0∉F := hω ▸ hx
    change sourceDirichletExitPayoff F g ω =
      sourceDirichletExitPayoff F g (fun n => ω (1+n))
    simpa only [Nat.add_comm] using sourceDirichletExitPayoff_shift F g ω hn
  have hs := sourceDirichlet_firstStep_integral S (sourceDirichletExitPayoff F g)
    (measurable_sourceDirichletExitPayoff F g) C hb
  change (∫ ω,sourceDirichletExitPayoff F g (sourceMarkovTimeShift S 1 ω)
    ∂homogeneousMarkovPathMeasure K hrow x) = _ at hs
  unfold sourceKakutaniFunction
  rw [integral_congr_ae he,hs]
  change (∑' y,((homogeneousMarkovPathMeasure K hrow x) {ω | ω 1=y}).toReal *
    ∫ ω,sourceDirichletExitPayoff F g ω ∂homogeneousMarkovPathMeasure K hrow y) = _
  simp_rw [sourceDirichlet_firstStep_atom]
  letI := transitionRowMeasure_isProbability K hrow x
  have hfin (y : E) : K x y≠⊤ := by
    rw [← source_transitionRowMeasure_singleton K x y]
    exact measure_ne_top _ _
  symm
  exact integral_sum_dirac hfin

end ProSto.Markov
