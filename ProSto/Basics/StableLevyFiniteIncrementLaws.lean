import ProSto.Basics.StableLevyProcessSemigroupLaws
import ProSto.Basics.StableLevyIndependentGroups

/-! Actual finite independent stable increments and their grouped sums.
The laws and mutual independence are derived, allowing empty blocks. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteIncrementLaw {ι : Type*} [Fintype ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ι → ℝ≥0) :
    Measure (ι → ℝ) := Measure.pi (fun i => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (r i))

instance stableLevyFiniteIncrementLaw_probability {ι : Type*} [Fintype ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ι → ℝ≥0) :
    IsProbabilityMeasure (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r) := by
  unfold stableLevyFiniteIncrementLaw
  infer_instance

theorem stableLevyFiniteIncrementLaw_eval {ι : Type*} [Fintype ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ι → ℝ≥0) (i : ι) :
    HasLaw (fun x : ι → ℝ => x i) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (r i))
      (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r) :=
  (measurePreserving_eval (fun j => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (r j)) i).hasLaw

theorem stableLevyFiniteIncrementLaw_independent {ι : Type*} [Fintype ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ι → ℝ≥0) :
    iIndepFun (fun i (x : ι → ℝ) => x i) (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

theorem stableLevy_independent_finset_sum_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ι → ℝ≥0)
    (hl : ∀ i, HasLaw (X i) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (r i)) P)
    (s : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ s, X i ω)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (∑ i ∈ s, r i)) P := by
  refine ⟨(Finset.measurable_sum s (fun i _ => hm i)).aemeasurable,?_⟩
  apply Measure.ext_of_charFun
  funext θ
  rw [(hi.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm i).aemeasurable)]
  simp only [Finset.prod_apply,(hl _).map_eq]
  simp_rw [stableLevyProcessMarginal_characteristic]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

theorem stableLevyFiniteIncrementLaw_grouped {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ι → ℝ≥0) (s : J → Finset ι) (hd : Pairwise (fun j k => Disjoint (s j) (s k))) :
    HasLaw (fun x : ι → ℝ => fun j => ∑ i ∈ s j, x i)
      (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 (fun j => ∑ i ∈ s j, r i))
      (stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r) := by
  let P := stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r
  have hi := stableLevyFiniteIncrementLaw_independent α p hα hα2 hp0 hp1 r
  have hg := stableLevy_disjoint_sums_independent P (fun i (x : ι → ℝ) => x i)
    (fun i => measurable_pi_apply i) hi s hd
  exact hg.hasLaw_pi (fun j => stableLevy_independent_finset_sum_hasLaw P
    (fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) hi α p hα hα2 hp0 hp1 r
    (stableLevyFiniteIncrementLaw_eval α p hα hα2 hp0 hp1 r) (s j))

end ProSto.Basics
