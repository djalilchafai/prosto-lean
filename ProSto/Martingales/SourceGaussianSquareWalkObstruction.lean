import ProSto.Martingales.SourceIndependentSquareSumMartingale
import ProSto.Martingales.SourceFairWalkTransformRepresentation
import ProSto.Martingales.SourceDiscreteTransformFormula
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The fair-walk representation and its Gaussian obstruction at the first step. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem source_normal_square_not_multiple (Z : Ω → ℝ) (hl : HasLaw Z (gaussianReal 0 1) P)
    (c : ℝ) : ¬ (fun ω => (Z ω)^2 - 1) =ᵐ[P] (fun ω => c * Z ω) := by
  intro he
  have hg := (hl.ae_iff (p := fun z : ℝ => z^2-1=c*z) (by fun_prop)).mp he
  have hv : (fun z : ℝ => z^2-1) =ᵐ[volume] (fun z => c*z) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)).ae_le hg
  have hzero := congrFun (Measure.eq_of_ae_eq hv (by fun_prop) (by fun_prop)) 0
  norm_num at hzero

theorem source_gaussian_square_walk_obstruction (Z : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (Z k))
    (hind : iIndepFun Z P) (hl : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) :
    let X := simpleWalkPath Z
    let M := fun n ω => (X n ω)^2 - (n:ℝ)
    let F := Filtration.natural X (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    Martingale M F P ∧ (∀ ω, M 1 ω = (Z 0 ω)^2 - 1) ∧
    (∀ n ω, M (n+1) ω-M n ω = 2*Z n ω*X n ω + (Z n ω)^2 - 1) ∧
    ¬ ∃ H : ℕ → Ω → ℝ, IsStronglyPredictable F H ∧
      ∀ n, (fun ω => M n ω-M 0 ω) =ᵐ[P] discreteTransform H X n := by
  intro X M F
  have hM := source_independent_square_sum_martingale P Z hm hind
    (fun n => (hl n).memLp (memLp_id_gaussianReal 2)) 0 1
    (fun n => (hl n).integral_eq.trans integral_id_gaussianReal)
    (fun n => by rw [(hl n).variance_eq,variance_id_gaussianReal]; norm_num)
  refine ⟨by simpa [M,X,F] using hM,fun ω => by simp [M,X,simpleWalkPath],?_,?_⟩
  · intro n ω
    simp only [M,X,simpleWalkPath,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring
  · rintro ⟨H,hp,hrep⟩
    have hh := (hp.measurable_add_one 0).measurable
    change Measurable[F 0] (H 1) at hh
    rw [show F = simpleWalkIncrementFiltration Z hm from simpleWalk_naturalFiltration_eq_incrementFiltration Z hm] at hh
    obtain ⟨f,_,hf⟩ := Measurable.exists_eq_measurable_comp
      (mY := borel (Fin 0 → ℝ)) (f := simpleWalkIncrementHistory Z 0) hh
    let c := f (fun i => Fin.elim0 i)
    have he (ω : Ω) : H 1 ω = c := by
      have heq : simpleWalkIncrementHistory Z 0 ω = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
      simpa [Function.comp_def,heq,c] using congrFun hf ω
    apply source_normal_square_not_multiple P (Z 0) (hl 0) c
    filter_upwards [hrep 1] with ω hω
    simpa [M,X,simpleWalkPath,discreteTransform,he] using hω

end ProSto.Martingales
