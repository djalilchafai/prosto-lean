import ProSto.Conditioning.SourceConvexArchiveLossBoundary
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! A reading of the archived comment at ch-conditionnement.tex:663–664
which replaces each centered square in the decomposition by a convex loss. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning.ConvexArchiveCentered

def fair : Measure (Fin 2) := bernoulliMeasure 0 1 ⟨1/2,by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

def sign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- Centering the absolute loss at the conditional and unconditional means
gives 1 on the left and 1 + 1 on the right of the putative identity. -/
theorem absolute_loss_decomposition_counterexample :
    let P := fair.prod fair
    let B := MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance
    let X := fun i : Fin 2 × Fin 2 => sign i.1 + sign i.2
    let M := P[X|B]
    let m := ∫ i, X i ∂P
    MemLp X 2 P ∧ ConvexOn ℝ univ (fun x : ℝ => |x|) ∧
    m = 0 ∧ M =ᵐ[P] (fun i => sign i.1) ∧
    (∫ i, |X i - m| ∂P) = 1 ∧
    (∫ i, |X i - M i| ∂P) = 1 ∧ (∫ i, |M i - m| ∂P) = 1 ∧
    (∫ i, |X i - m| ∂P) ≠ (∫ i, |X i - M i| ∂P) + ∫ i, |M i - m| ∂P := by
  intro P B X M m
  let S := fun i : Fin 2 × Fin 2 => sign i.1
  let T := fun i : Fin 2 × Fin 2 => sign i.2
  have mean (f : Fin 2 × Fin 2 → ℝ) : (∫ i, f i ∂P) =
      (f (0,0) + f (0,1) + f (1,0) + f (1,1))/4 := by
    rw [show P = fair.prod fair from rfl, integral_prod _ Integrable.of_finite]
    simp only [fair,integral_bernoulliMeasure]
    norm_num
    ring
  have hm : m = 0 := by rw [show m = ∫ i, X i ∂P from rfl,mean]; norm_num [X,sign]
  have ht : (∫ i, T i ∂P) = 0 := by rw [mean]; norm_num [T,sign]
  have hs : StronglyMeasurable[B] S :=
    ((measurable_of_countable sign).comp (comap_measurable Prod.fst)).stronglyMeasurable
  let D := MeasurableSpace.comap (Prod.snd : Fin 2 × Fin 2 → Fin 2) inferInstance
  have htm : StronglyMeasurable[D] T :=
    ((measurable_of_countable sign).comp (comap_measurable Prod.snd)).stronglyMeasurable
  have hind : Indep D B P :=
    (indepFun_prod (μ := fair) (ν := fair) (X := id) (Y := id) measurable_id measurable_id).symm
  have hcond := condExp_indep_eq (μ := P) measurable_snd.comap_le measurable_fst.comap_le htm hind
  have hM : M =ᵐ[P] S := by
    have hsum := condExp_add (Integrable.of_finite (μ := P) (f := S))
      (Integrable.of_finite (μ := P) (f := T)) B
    rw [condExp_of_stronglyMeasurable measurable_fst.comap_le hs Integrable.of_finite] at hsum
    filter_upwards [hsum,hcond] with i hi hj
    change M i = S i + P[T|B] i at hi
    change P[T|B] i = ∫ j, T j ∂P at hj
    rw [hj,ht,add_zero] at hi
    exact hi
  have hL : (∫ i, |X i-m| ∂P) = 1 := by rw [hm,mean]; norm_num [X,sign]
  have hR₁ : (∫ i, |X i-M i| ∂P) = 1 := by
    calc
      _ = ∫ i, |X i-S i| ∂P := integral_congr_ae (hM.mono fun i hi => by rw [hi])
      _ = _ := by rw [mean]; norm_num [X,S,sign]
  have hR₂ : (∫ i, |M i-m| ∂P) = 1 := by
    rw [hm]
    calc
      _ = ∫ i, |S i-0| ∂P := integral_congr_ae (hM.mono fun i hi => by rw [hi])
      _ = _ := by rw [mean]; norm_num [S,sign]
  let _ : MeasurableSpace (Fin 2 × Fin 2) := Prod.instMeasurableSpace
  refine ⟨MemLp.of_bound (measurable_of_countable X).aestronglyMeasurable 2 ?_,
    sourceConvexArchive_absolute_convex,hm,hM,hL,hR₁,hR₂,?_⟩
  · filter_upwards with i
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j <;> norm_num [X,sign,Real.norm_eq_abs]
  · rw [hL,hR₁,hR₂]
    norm_num

end ProSto.Conditioning.ConvexArchiveCentered
