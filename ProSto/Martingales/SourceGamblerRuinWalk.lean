import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SourceIndependentSquareSumMartingale
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Process.HittingTime

/-! The original iid stakes, two wealth barriers, and compensated martingales in
the gambler's ruin example. The zero-indexed stake is the first toss. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_ruin_signed_stakes (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) :
    iIndepFun Z P ∧ (∀ᵐ ω ∂P, ∀ k, Z k ω = 1 ∨ Z k ω = -1) ∧
    ∀ k, P.real {ω | Z k ω=1} = p ∧ P.real {ω | Z k ω = -1} = 1-p ∧
      MemLp (Z k) 2 P ∧ (∫ ω, Z k ω ∂P) = 2*p-1 ∧ Var[Z k;P] = 4*p*(1-p) := by
  let ν := bernoulliMeasure (1 : ℝ) (-1) p
  have hsign : ∀ᵐ z ∂ν, z = 1 ∨ z = -1 := by
    rw [ae_iff]; apply bernoulliMeasure_apply_of_notMem_of_notMem
    · measurability
    · simp
    · simp
  have hmean : (∫ z, z ∂ν) = 2*p-1 := by
    rw [integral_bernoulliMeasure]; simp; ring
  have hvar : Var[id;ν] = 4*p*(1-p) := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    change (∫ z, (z - ∫ y, y ∂ν)^2 ∂ν) = _
    rw [hmean,integral_bernoulliMeasure]; simp; ring
  have h2 : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_bernoulliMeasure _ _ _ _)
  refine ⟨hi, ae_all_iff.mpr (fun k => ((hl k).ae_iff (by fun_prop)).mpr hsign), fun k => ?_⟩
  have mass (v : ℝ) : P.real {ω | Z k ω=v} = ν.real {v} := by
    rw [show ν = bernoulliMeasure (1:ℝ) (-1) p from rfl,←(hl k).map_eq, map_measureReal_apply (hm k) (measurableSet_singleton _)]
    rfl
  refine ⟨?_,?_,(hl k).memLp h2,(hl k).integral_eq.trans hmean,(hl k).variance_eq.trans hvar⟩
  · rw [mass]; norm_num [ν]
  · rw [mass]; norm_num [ν]

theorem source_ruin_walk_and_barriers (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := simpleWalkPath Z
    let W := fun n ω => (a:ℝ) + S n ω
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let T := hittingAfter S {-(a:ℝ), (b:ℝ)} 1
    (∀ ω, W 0 ω = a ∧ S 0 ω = 0) ∧
      (∀ n ω, S n ω = ∑ k ∈ Finset.range n, Z k ω) ∧
      (∀ n ω, (W n ω = 0 ↔ S n ω = -(a:ℝ)) ∧ (W n ω = (a:ℝ)+b ↔ S n ω = b)) ∧
      0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ IsStoppingTime F T ∧
      ∀ (n : ℕ) ω, T ω ≤ n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ (S j ω = -(a:ℝ) ∨ S j ω = b) := by
  intro S W F T
  refine ⟨fun ω => by simp [W,S,simpleWalkPath],fun _ _ => rfl,fun _ _ => ?_,
    by exact_mod_cast ha,by exact_mod_cast hb,?_,?_⟩
  · dsimp [W]; constructor <;> constructor <;> intro h <;> linarith
  · exact (Filtration.stronglyAdapted_natural _).adapted.isStoppingTime_hittingAfter (by measurability)
  · intro n ω
    rw [show T = hittingAfter S {-(a:ℝ), (b:ℝ)} 1 from rfl,Nat.cast_withTop,hittingAfter_le_iff]
    simp [and_assoc]

theorem source_ruin_compensated_martingales (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) :
    let S := simpleWalkPath Z
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let A := fun n ω => S n ω - (n:ℝ)*(2*p-1)
    Martingale A F P ∧ Martingale (fun n ω => (A n ω)^2 - (n:ℝ)*(4*p*(1-p))) F P := by
  intro S F A
  have facts := (source_ruin_signed_stakes P Z hm hi p hl).2.2
  have two n := (facts n).2.2.1
  have mean n := (facts n).2.2.2.1
  have var n := (facts n).2.2.2.2
  have ha := (source_independent_sum_martingale P Z hm hi (fun n => (two n).integrable one_le_two)
    0 (2*p-1) mean).2.2.2.2.2.2.1
  have hv : 0 ≤ 4*(p:ℝ)*(1-p) := mul_nonneg (mul_nonneg (by norm_num) p.prop.1) (sub_nonneg.mpr p.prop.2)
  have he := Real.sq_sqrt hv
  have hb := source_independent_square_sum_martingale P Z hm hi two _ (Real.sqrt _) mean
    (fun n => (var n).trans he.symm)
  exact ⟨by simpa [A,S,F] using ha,by simpa only [he] using hb⟩

end ProSto.Martingales
