import ProSto.Martingales.SourceGaussianSquareWalkObstruction
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! The archived square-walk expansion is exact. Failure of the sign identity
alone cannot rule out a predictable representation for a different increment law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem archived_square_walk_nonsign_representation :
    let p : unitInterval := ⟨1/5,by norm_num⟩
    let ν := Ber((2:ℝ), -1/2, p)
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    let Z := fun n (ω : ℕ → ℝ) => ω n
    let X := simpleWalkPath Z
    let M := fun n ω => (X n ω)^2 - (n:ℝ)
    let F := Filtration.natural X
      (fun n => (simpleWalkPath_measurable Z (fun k => measurable_pi_apply k) n).stronglyMeasurable)
    iIndepFun Z P ∧ (∀ k, HasLaw (Z k) ν P) ∧
    (∫ x, x ∂ν) = 0 ∧ (∫ x, x^2 ∂ν) = 1 ∧ Martingale M F P ∧
    ∃ H : ℕ → (ℕ → ℝ) → ℝ, H 0 = 0 ∧ IsStronglyPredictable F H ∧
      ∀ᵐ ω ∂P, ∀ n, (Z n ω)^2 ≠ 1 ∧
        M (n+1) ω-M n ω = 2*Z n ω*X n ω + (Z n ω)^2 - 1 ∧
        M (n+1) ω-M n ω = H (n+1) ω*Z n ω ∧
        M n ω-M 0 ω = discreteTransform H X n ω := by
  intro p ν P Z X M F
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hl (n : ℕ) : HasLaw (Z n) ν P := ⟨(measurable_pi_apply n).aemeasurable,Measure.infinitePi_map_eval _ n⟩
  have hmean : (∫ x, x ∂ν) = 0 := by rw [integral_bernoulliMeasure]; norm_num [p]
  have hsq : (∫ x, x^2 ∂ν) = 1 := by rw [integral_bernoulliMeasure]; norm_num [p]
  have hvar : Var[id;ν] = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simpa [id_def,hmean] using hsq
  have h2 : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_bernoulliMeasure _ _ _ _)
  have hm := source_independent_square_sum_martingale P Z (fun k => measurable_pi_apply k) hi
    (fun k => (hl k).memLp h2) 0 1 (fun k => (hl k).integral_eq.trans hmean)
    (fun k => by rw [(hl k).variance_eq,hvar]; norm_num)
  let H : ℕ → (ℕ → ℝ) → ℝ := fun k => match k with
    | 0 => 0
    | j+1 => fun ω => 2*X j ω + 3/2
  have hp : IsStronglyPredictable F H := by
    apply IsStronglyPredictable.iff_measurable_add_one.mpr
    refine ⟨stronglyMeasurable_const,?_⟩
    intro j
    have hx : StronglyMeasurable[F j] (X j) := Filtration.stronglyAdapted_natural
      (fun k => (simpleWalkPath_measurable Z (fun l => measurable_pi_apply l) k).stronglyMeasurable) j
    exact (stronglyMeasurable_const.mul hx).add stronglyMeasurable_const
  have hsupport : ∀ᵐ x ∂ν, x = 2 ∨ x = -1/2 := by
    rw [ae_iff]; apply bernoulliMeasure_apply_of_notMem_of_notMem
    · measurability
    · simp
    · simp
  have hZ (k : ℕ) : ∀ᵐ ω ∂P, Z k ω = 2 ∨ Z k ω = -1/2 :=
    ((hl k).ae_iff (by fun_prop)).mpr hsupport
  refine ⟨hi,hl,hmean,hsq,by simpa [M,X,F] using hm,H,rfl,hp,?_⟩
  filter_upwards [ae_all_iff.mpr hZ] with ω hw
  have hex (n : ℕ) : M (n+1) ω-M n ω = 2*Z n ω*X n ω + (Z n ω)^2 - 1 := by
    simp only [M,X,simpleWalkPath,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring
  have hmul (n : ℕ) : M (n+1) ω-M n ω = H (n+1) ω*Z n ω := by
    rw [hex]; change _ = (2*X n ω+3/2)*Z n ω
    rcases hw n with h|h <;> rw [h] <;> ring
  intro n
  refine ⟨by rcases hw n with h|h <;> rw [h] <;> norm_num,hex n,hmul n,?_⟩
  induction n with
  | zero => simp [discreteTransform]
  | succ n ih =>
    have hh := (source_discrete_transform_formula H X).2.2 n ω
    have hd := congrFun (simpleWalkPath_increment Z n) ω
    change X (n+1) ω-X n ω = Z n ω at hd
    rw [hd] at hh
    linarith [hmul n]

end ProSto.Martingales
