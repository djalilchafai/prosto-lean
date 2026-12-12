import ProSto.Conditioning.SourceConvexArchiveExtendedInfiniteMoment
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Genuine original L2 input with an infinite finite-convex moment.
This witnesses the extended domain absent from the finite companion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceConvexExtendedHalf : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
def sourceConvexExtendedGeometric : Measure ℕ := geometricMeasure sourceConvexExtendedHalf
instance : IsProbabilityMeasure sourceConvexExtendedGeometric :=
  inferInstanceAs (IsProbabilityMeasure (geometricMeasure sourceConvexExtendedHalf))
def sourceConvexExtendedGeometricInput (n : ℕ) : ℝ := n
def sourceConvexExtendedExponential (t : ℝ) : ℝ := Real.exp (Real.log 2*t)

private theorem sourceConvexExtendedHalf_ne_zero : sourceConvexExtendedHalf ≠ 0 := by
  intro h
  have he := congrArg (fun p : unitInterval => (p:ℝ)) h
  norm_num [sourceConvexExtendedHalf] at he

theorem sourceConvexExtended_geometric_input_L2 :
    MemLp sourceConvexExtendedGeometricInput 2 sourceConvexExtendedGeometric := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  apply (integrable_geometricMeasure_iff sourceConvexExtendedHalf_ne_zero).mpr
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/2:ℝ)‖<1)).mul_right (1/2:ℝ)
  convert hs using 1
  ext n
  simp only [sourceConvexExtendedHalf,sourceConvexExtendedGeometricInput,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (n:ℝ))]
  ring

theorem sourceConvexExtended_exponential_convex : ConvexOn ℝ univ sourceConvexExtendedExponential := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have h := convexOn_exp.2 (mem_univ (Real.log 2*x)) (mem_univ (Real.log 2*y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold sourceConvexExtendedExponential
  convert h using 1 <;> congr 1 <;> ring

theorem sourceConvexExtended_exponential_at_nat (n : ℕ) :
    sourceConvexExtendedExponential n=(2:ℝ)^n := by
  simp only [sourceConvexExtendedExponential,mul_comm (Real.log 2),Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem sourceConvexExtended_geometric_infinite_convex_moment :
    ¬Integrable (fun n => sourceConvexExtendedExponential (sourceConvexExtendedGeometricInput n))
      sourceConvexExtendedGeometric := by
  intro hi
  have hs := (integrable_geometricMeasure_iff sourceConvexExtendedHalf_ne_zero).mp hi
  have he : (fun n => (1-(sourceConvexExtendedHalf:ℝ))^n*(sourceConvexExtendedHalf:ℝ)*
      ‖sourceConvexExtendedExponential (sourceConvexExtendedGeometricInput n)‖)=
      fun _ : ℕ => (1/2:ℝ) := by
    funext n
    rw [sourceConvexExtendedGeometricInput,sourceConvexExtended_exponential_at_nat]
    simp only [sourceConvexExtendedHalf,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) n)]
    calc
      _ = ((1/2:ℝ)^n*2^n)*(1/2) := by norm_num only; ring
      _ = _ := by rw [←mul_pow]; norm_num
  rw [he] at hs
  have hc : (1/2:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at hc

theorem sourceConvexExtended_actual_infinite_dispersion :
    sourceConvexArchiveExtendedDispersion sourceConvexExtendedGeometric sourceConvexExtendedGeometricInput
      sourceConvexExtendedExponential sourceConvexExtended_exponential_convex=∞ :=
  sourceConvexExtended_infinite_dispersion _ _
    (sourceConvexExtended_geometric_input_L2.integrable (by norm_num)) _ _
    sourceConvexExtended_geometric_infinite_convex_moment

end ProSto.Conditioning
