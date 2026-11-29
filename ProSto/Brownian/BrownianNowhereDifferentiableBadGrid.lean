import ProSto.Brownian.BrownianNowhereDifferentiableGridProbability
import Mathlib.MeasureTheory.Measure.Real

/-! The union over all possible cells on each finite horizon has a derived
geometric probability bound. This controls random exceptional time locations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace ProSto.Brownian

def brownianNowhereBadGrid {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (K C m : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (K*brownianNowhereCount m+1), brownianNowhereTripleEvent B C m k

lemma brownianNowhere_count_cube_scale (m : ℕ) :
    (brownianNowhereCount m : ℝ)*((1/2 : ℝ)^m)^3=(1/2 : ℝ)^m := by
  simp only [brownianNowhereCount,Nat.cast_pow,Nat.cast_ofNat]
  rw [←pow_mul,Nat.mul_comm,pow_mul,←mul_pow]
  norm_num

lemma brownianNowhere_bad_grid_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (K C m : ℕ) :
    P.real (brownianNowhereBadGrid B K C m)≤((K : ℝ)+1)*(16*(C : ℝ))^3*(1/2 : ℝ)^m := by
  have hn : (1 : ℝ)≤brownianNowhereCount m := by exact_mod_cast (brownianNowhereCount_pos m)
  have hcnt : ((K*brownianNowhereCount m+1 : ℕ) : ℝ)≤((K : ℝ)+1)*(brownianNowhereCount m : ℝ) := by
    push_cast
    nlinarith
  calc
    _ ≤ ∑ k ∈ Finset.range (K*brownianNowhereCount m+1), P.real (brownianNowhereTripleEvent B C m k) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (K*brownianNowhereCount m+1), (16*(C : ℝ)*(1/2 : ℝ)^m)^3 :=
      Finset.sum_le_sum (fun k _ => brownianNowhere_grid_triple_probability P B hi hl C m k)
    _ = ((K*brownianNowhereCount m+1 : ℕ) : ℝ)*(16*(C : ℝ)*(1/2 : ℝ)^m)^3 := by simp
    _ ≤ (((K : ℝ)+1)*(brownianNowhereCount m : ℝ))*(16*(C : ℝ)*(1/2 : ℝ)^m)^3 :=
      mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = ((K : ℝ)+1)*(16*(C : ℝ))^3*((brownianNowhereCount m : ℝ)*((1/2 : ℝ)^m)^3) := by ring
    _ = _ := by rw [brownianNowhere_count_cube_scale]

lemma brownianNowhere_bad_grid_probability_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (K C : ℕ) : Tendsto (fun m => P.real (brownianNowhereBadGrid B K C m)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg))
    (Eventually.of_forall (brownianNowhere_bad_grid_probability P B hi hl K C))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num)).const_mul
    (((K : ℝ)+1)*(16*(C : ℝ))^3)

end ProSto.Brownian
