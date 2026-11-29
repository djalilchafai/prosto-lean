import ProSto.Brownian.LevyHaarTimeCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The actual limit of the integrated Haar expansion is a continuous
centered Gaussian process with Brownian covariance on the unit interval. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
noncomputable section

namespace ProSto.Brownian

def levyHaarLimit {Ω : Type*} (X : ℕ → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  (t:ℝ)*X 0 ω + ∑' j, levyDyadicLevel (fun k => X k ω) j t

private theorem prefix_formula (t : unitInterval) (x : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (2^N), inner ℝ (levyHaarTimeCoordinates t) (preBrownianSequenceBasis k) * x k) =
      (t:ℝ)*x 0 + ∑ j ∈ Finset.range N, levyDyadicLevel x j t := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero,
      levyHaarTimeCoordinates_coefficient]
    change inner ℝ (brownianIntervalVector 0 t) (brownianIntervalVector 0 1) * x 0 = _
    rw [brownianIntervalVector_inner,min_eq_left t.2.2,max_self,sub_zero,max_eq_left t.2.1]
  | succ N ih =>
    rw [show 2^(N+1) = 2^N + 2^N by rw [pow_succ]; omega,
      Finset.sum_range_add,ih,Finset.sum_range_succ,←add_assoc]
    apply congrArg ((t:ℝ)*x 0 + ∑ j ∈ Finset.range N, levyDyadicLevel x j t + ·)
    rw [levyDyadicLevel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [levyHaarTimeCoordinates_coefficient,levyHaarSequence_at _ _ (Finset.mem_range.mp hk),
      levy_haar_indicator_coefficient,mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P) (hi : iIndepFun X P)

include hm hX hi

theorem levyHaarLimit_fixed_time (t : unitInterval) :
    levyHaarLimit X t =ᵐ[P] preBrownianHilbertVariable P X hX preBrownianSequenceBasis hi
      (levyHaarTimeCoordinates t) := by
  let f := levyHaarTimeCoordinates t
  let A := fun (N : ℕ) (ω : Ω) => (t:ℝ)*X 0 ω +
    ∑ j ∈ Finset.range N, levyDyadicLevel (fun k => X k ω) j t
  have hA (N) : Measurable (A N) := by unfold A levyDyadicLevel; fun_prop
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => A N ω) atTop (𝓝 (levyHaarLimit X t ω)) := by
    filter_upwards [levy_dyadic_series_uniform P X hX] with ω hω
    exact hω.1.tendsto_at t
  apply tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae (fun N => (hA N).aestronglyMeasurable) hlim)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hN : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply ((preBrownianHilbertVariable_L2_tendsto P X hX preBrownianSequenceBasis hi f).comp hN).congr'
  filter_upwards [] with N
  apply eLpNorm_congr_ae
  have hp := Lp.coeFn_fun_finsetSum (Finset.range (2^N))
    (fun k => inner ℝ f (preBrownianSequenceBasis k) • preBrownianNormalLp P X hX k)
  have hc (k : ℕ) := (Lp.coeFn_smul (inner ℝ f (preBrownianSequenceBasis k))
    (preBrownianNormalLp P X hX k)).trans
    ((preBrownianNormalLp_ae P X hX k).fun_comp (fun z : ℝ => inner ℝ f (preBrownianSequenceBasis k) • z))
  filter_upwards [hp,ae_all_iff.mpr hc] with ω hpω hcω
  change (∑ k ∈ Finset.range (2^N), inner ℝ f (preBrownianSequenceBasis k) • preBrownianNormalLp P X hX k :
      Lp ℝ 2 P) ω - _ = A N ω - _
  rw [hpω]
  apply congrArg (· - _)
  change _ = (t:ℝ)*X 0 ω + ∑ j ∈ Finset.range N, levyDyadicLevel (fun k => X k ω) j t
  rw [←prefix_formula t (fun k => X k ω) N]
  exact Finset.sum_congr rfl fun k _ => hcω k

theorem levy_haar_limit_brownian_characterization :
    IsGaussianProcess (levyHaarLimit X) P ∧
    (∀ t, P[levyHaarLimit X t] = 0) ∧
    (∀ s t, covariance (levyHaarLimit X s) (levyHaarLimit X t) P = min (s:ℝ) t) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => levyHaarLimit X t ω)) ∧
    (∀ ω, levyHaarLimit X 0 ω = 0) := by
  let Y := fun t => preBrownianHilbertVariable P X hX preBrownianSequenceBasis hi (levyHaarTimeCoordinates t)
  have he (t) : levyHaarLimit X t =ᵐ[P] Y t := levyHaarLimit_fixed_time P X hm hX hi t
  refine ⟨(preBrownianHilbertVariable_isGaussianProcess P X hX preBrownianSequenceBasis hi
      levyHaarTimeCoordinates).congr (fun t => (he t).symm),
    fun t => (integral_congr_ae (he t)).trans (preBrownianHilbertVariable_integral P X hX _ hi _),?_,?_,?_⟩
  · intro s t
    have heq : covariance (levyHaarLimit X s) (levyHaarLimit X t) P = covariance (Y s) (Y t) P := by
      simp only [covariance,integral_congr_ae (he s),integral_congr_ae (he t)]
      apply integral_congr_ae
      filter_upwards [he s,he t] with ω h₁ h₂
      rw [h₁,h₂]
    exact heq.trans ((preBrownianHilbertVariable_covariance P X hX _ hi _ _).trans
      (levyHaarTimeCoordinates_inner s t))
  · filter_upwards [levy_dyadic_series_uniform P X hX] with ω hω
    exact hω.2.comp continuous_subtype_val
  · intro ω
    have hz (j k : ℕ) : levyDyadicTent j k 0 = 0 := by
      simpa [levyDyadicPoint] using levyDyadicTent_grid_zero j k 0 0 (Nat.zero_le _)
    simp [levyHaarLimit,levyDyadicLevel,hz]

end ProSto.Brownian
