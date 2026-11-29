import ProSto.Markov.IndependentProductKernel
import ProSto.Markov.SourceMarkovUnboundedConditionalMean

/-! Source `cv-aper`: genuinely independent original chains on the product
probability space. Their pair trajectory satisfies the primitive product
Markov rule, derived from the original two history/next-step identities. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def independentProductTrajectory (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (ω : Ω×Ω') (n : ℕ) : E×E := (S.trajectory ω.1 n, R.trajectory ω.2 n)

theorem independentProductTrajectory_measurable (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) :
    Measurable (independentProductTrajectory S R) := by
  apply measurable_pi_iff.mpr
  intro n
  exact ((sourceMarkovProcess_coordinate_measurable S n).comp measurable_fst).prodMk
    ((sourceMarkovProcess_coordinate_measurable R n).comp measurable_snd)

/-- The two entire coordinate chains are independent, by actual product
measure construction, rather than an independence field imposed on a pair. -/
theorem independentProductTrajectory_independent (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) :
    IndepFun (fun ω : Ω×Ω' => S.trajectory ω.1) (fun ω => R.trajectory ω.2) (S.measure.prod R.measure) := by
  letI := S.probability
  letI := R.probability
  exact indepFun_prod S.measurable_trajectory R.measurable_trajectory

theorem independentProductTrajectory_initial_atom (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (a : E×E) :
    (S.measure.prod R.measure) {ω | independentProductTrajectory S R ω 0=a} =
      independentProductWeight S.initialLaw R.initialLaw a := by
  letI := S.probability
  letI := R.probability
  have he : {ω | independentProductTrajectory S R ω 0=a} =
      {ω | S.trajectory ω 0=a.1} ×ˢ {ω | R.trajectory ω 0=a.2} := by
    ext ω
    simp [independentProductTrajectory, Prod.ext_iff]
  rw [he, Measure.prod_prod, S.initial_atom, R.initial_atom]
  rfl

/-- The literal pair history/next-state identity, including null histories. -/
theorem independentProductTrajectory_history_next_joint
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (n : ℕ) (a : Fin (n+1) → E×E) (b : E×E) :
    (S.measure.prod R.measure) {ω | (∀ i : Fin (n+1), independentProductTrajectory S R ω i.val=a i) ∧
      independentProductTrajectory S R ω (n+1)=b} =
      independentProductKernel S.transition (a (Fin.last n)) b *
        (S.measure.prod R.measure) {ω | ∀ i : Fin (n+1), independentProductTrajectory S R ω i.val=a i} := by
  letI := S.probability
  letI := R.probability
  let a₁ : Fin (n+1) → E := fun i => (a i).1
  let a₂ : Fin (n+1) → E := fun i => (a i).2
  have heA : {ω | ∀ i : Fin (n+1), independentProductTrajectory S R ω i.val=a i} =
      {ω | ∀ i : Fin (n+1), S.trajectory ω i.val=a₁ i} ×ˢ
        {ω | ∀ i : Fin (n+1), R.trajectory ω i.val=a₂ i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_prod, independentProductTrajectory, Prod.ext_iff, forall_and, a₁, a₂]
  have heB : {ω | (∀ i : Fin (n+1), independentProductTrajectory S R ω i.val=a i) ∧
      independentProductTrajectory S R ω (n+1)=b} =
      {ω | (∀ i : Fin (n+1), S.trajectory ω i.val=a₁ i) ∧ S.trajectory ω (n+1)=b.1} ×ˢ
        {ω | (∀ i : Fin (n+1), R.trajectory ω i.val=a₂ i) ∧ R.trajectory ω (n+1)=b.2} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_prod, independentProductTrajectory, Prod.ext_iff, forall_and, a₁, a₂]
    tauto
  rw [heA, heB, Measure.prod_prod, Measure.prod_prod,
    sourceMarkovProcess_history_next_joint S, sourceMarkovProcess_history_next_joint R, hK]
  dsimp [independentProductKernel, a₁, a₂]
  ring

/-- Actual independent product source chain, with original product initial
law and the printed K⊗K kernel; no desired Markov contract is an input. -/
def independentProductSourceProcess
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition) :
    SourceMarkovProcess (Ω×Ω') (E×E) where
  measure := S.measure.prod R.measure
  probability := by letI := S.probability; letI := R.probability; infer_instance
  trajectory := independentProductTrajectory S R
  measurable_trajectory := independentProductTrajectory_measurable S R
  initialLaw := independentProductWeight S.initialLaw R.initialLaw
  initialLaw_sum := independentProductWeight_sum S.initialLaw R.initialLaw S.initialLaw_sum R.initialLaw_sum
  transition := independentProductKernel S.transition
  transition_row_sum := independentProductKernel_row_sum S.transition S.transition_row_sum
  initial_atom := independentProductTrajectory_initial_atom S R
  markov_conditional := by
    intro n a b hpos
    letI := S.probability
    letI := R.probability
    rw [independentProductTrajectory_history_next_joint S R hK,
      ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]

/-- The original marginal laws are preserved by the actual product coupling. -/
theorem independentProductSourceProcess_coordinate_laws
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (n : ℕ) :
    Measure.map (fun ω : Ω×Ω' => (independentProductTrajectory S R ω n).1) (S.measure.prod R.measure) =
      Measure.map (fun ω => S.trajectory ω n) S.measure ∧
    Measure.map (fun ω : Ω×Ω' => (independentProductTrajectory S R ω n).2) (S.measure.prod R.measure) =
      Measure.map (fun ω => R.trajectory ω n) R.measure := by
  letI := S.probability
  letI := R.probability
  constructor
  · change Measure.map ((fun ω => S.trajectory ω n) ∘ Prod.fst) (S.measure.prod R.measure) = _
    rw [← Measure.map_map (sourceMarkovProcess_coordinate_measurable S n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  · change Measure.map ((fun ω => R.trajectory ω n) ∘ Prod.snd) (S.measure.prod R.measure) = _
    rw [← Measure.map_map (sourceMarkovProcess_coordinate_measurable R n) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]

end ProSto.Markov
