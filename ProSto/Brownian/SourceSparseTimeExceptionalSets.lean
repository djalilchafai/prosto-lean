import ProSto.Brownian.SourceSparseTimeCriterion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The quantifier obstruction in the archived French argument, lines 932–935. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProSto.Brownian

private noncomputable def witnessTimes (x : ℝ) (n : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0)^n + ⟨Real.exp x, (Real.exp_pos _).le⟩

private theorem witnessTimes_sparse (x : ℝ) :
    (∀ n, 0 < witnessTimes x n) ∧ Summable (fun n => 1/(witnessTimes x n : ℝ)) := by
  have hle (n : ℕ) : (2 : ℝ≥0)^n ≤ witnessTimes x n := le_add_of_nonneg_right zero_le
  refine ⟨fun n => lt_of_lt_of_le (by positivity) (hle n), ?_⟩
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  apply hs.of_nonneg_of_le (fun n => by positivity)
  intro n
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle n)

/-- The set of admissible sparse sequences is uncountable. On a nonatomic
Gaussian probability space there is a process with measurable time sections
which vanishes at every term of each prescribed sequence almost surely, yet
every sample has its own admissible sparse sequence on which every value is one. -/
theorem sparse_time_exceptional_sets :
    Uncountable {t : ℕ → ℝ≥0 // (∀ n, 0 < t n) ∧ Summable (fun n => 1/(t n : ℝ))} ∧
    ∃ F : ℝ≥0 → ℝ → ℝ, (∀ t, Measurable (F t)) ∧
      (∀ t : ℕ → ℝ≥0, ∀ᵐ x ∂gaussianReal 0 1, ∀ n, F (t n) x = 0) ∧
      ∀ x : ℝ, (∃ t : ℕ → ℝ≥0, (∀ n, 0 < t n) ∧ Summable (fun n => 1/(t n : ℝ)) ∧
        ∀ n, F (t n) x = 1) ∧ ¬ Tendsto (fun u => F u x) atTop (𝓝 0) := by
  classical
  let W := fun x : ℝ => (⟨witnessTimes x, witnessTimes_sparse x⟩ :
    {t : ℕ → ℝ≥0 // (∀ n, 0 < t n) ∧ Summable (fun n => 1/(t n : ℝ))})
  have hinj : Function.Injective W := by
    intro x y h
    have hh := congrArg (fun s => (((s : {t : ℕ → ℝ≥0 // _}).val 0 : ℝ≥0) : ℝ)) h
    change (1 : ℝ) + Real.exp x = 1 + Real.exp y at hh
    exact Real.exp_injective (add_left_cancel hh)
  let D := fun t : ℝ≥0 => {x : ℝ | ∃ k : ℕ, t = witnessTimes x k}
  have hcount (t : ℝ≥0) : (D t).Countable := by
    refine (countable_range (fun k : ℕ => Real.log ((t : ℝ) - (2 : ℝ)^k))).mono ?_
    rintro x ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    change Real.log (((2 : ℝ)^k + Real.exp x) - 2^k) = x
    rw [add_sub_cancel_left, Real.log_exp]
  let F := fun t => (D t).indicator (fun _ => (1 : ℝ))
  refine ⟨hinj.uncountable,F,fun t => measurable_const.indicator (hcount t).measurableSet,?_,?_⟩
  · intro t
    apply ae_all_iff.mpr
    intro n
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    have hz : gaussianReal 0 1 (D (t n)) = 0 := (hcount _).measure_zero _
    exact (ae_iff.mpr (by simpa using hz) : ∀ᵐ x ∂gaussianReal 0 1, x ∉ D (t n)).mono fun x hx =>
      indicator_of_notMem hx _
  · intro x
    have hone (n : ℕ) : F (witnessTimes x n) x = 1 :=
      indicator_of_mem (show x ∈ D (witnessTimes x n) from ⟨n,rfl⟩) _
    refine ⟨⟨witnessTimes x,(witnessTimes_sparse x).1,(witnessTimes_sparse x).2,hone⟩,fun h => ?_⟩
    have hc := (tendsto_zero_iff_all_sparse_times _).mp h (witnessTimes x)
      (witnessTimes_sparse x).1 (witnessTimes_sparse x).2
    have h1 : Tendsto (fun n => F (witnessTimes x n) x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hone n).symm)
    exact zero_ne_one (tendsto_nhds_unique hc h1)

end ProSto.Brownian
