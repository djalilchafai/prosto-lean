import ProSto.Basics.StableLevyOriginalIidModel
import Mathlib.Probability.Moments.Variance

/-! Genuine first and second moments of finite iid mark sums. L2 is a
hypothesis on the marks used in this technical lemma, and will be derived
from the bounded small-jump bands, never added to the original heavy law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_iid_sum_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (hl : ∀ i, HasLaw (X i) μ P) (hμ : Integrable (id : ℝ → ℝ) μ) (n : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range n, X i ω ∂P) = (n : ℝ)*(∫ x : ℝ, x ∂μ) := by
  calc
    _ = ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P := integral_finsetSum _ (fun i _ => (hl i).integrable hμ)
    _ = ∑ i ∈ Finset.range n, ∫ x : ℝ, x ∂μ := Finset.sum_congr rfl (fun i _ => (hl i).integral_eq)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem stableLevy_iid_sum_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) (hμ : MemLp (id : ℝ → ℝ) 2 μ) (n : ℕ) :
    Var[(fun ω => ∑ i ∈ Finset.range n, X i ω);P] = (n : ℝ)*Var[id;μ] := by
  have heSum : (fun ω => ∑ i ∈ Finset.range n, X i ω) = (∑ i ∈ Finset.range n, X i) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [heSum]
  have hv := IndepFun.variance_sum (s := Finset.range n) (fun i _ => (hl i).memLp hμ)
    (fun i _ j _ hij => hi.indepFun hij)
  have he (i : ℕ) : Var[X i;P] = Var[id;μ] := (hl i).variance_eq
  simp_rw [he] at hv
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hv

theorem stableLevy_iid_sum_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) (hμ : MemLp (id : ℝ → ℝ) 2 μ) (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, X i ω)^2 ∂P) =
      (n : ℝ)*Var[id;μ]+(n : ℝ)^2*(∫ x : ℝ, x ∂μ)^2 := by
  have hsum : MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 P := memLp_finsetSum _ (fun i _ => (hl i).memLp hμ)
  have hμ1 : Integrable (id : ℝ → ℝ) μ := hμ.integrable (by norm_num)
  have hv := variance_eq_sub hsum
  rw [stableLevy_iid_sum_variance P X μ hl hi hμ n,stableLevy_iid_sum_mean P X μ hl hμ1 n] at hv
  simp only [Pi.pow_apply] at hv
  nlinarith

end ProSto.Basics
