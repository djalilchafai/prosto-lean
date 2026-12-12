import ProSto.Poisson.CtmcActualFiniteRunMixture

/-! Summation over the original run-count vectors gives the joint
exponential holding-duration law of each finite actual jump-state prefix. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_actual_finite_run_exponential_law (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (x : ℕ → E) (r : ℕ) (hxy : ∀ j,j < r → x (j+1) ≠ x j)
    (hnonabs : ∀ j,j < r → S.transition (x j) (x j) < 1) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcActualDurationVector S A r) =
      (S.initialLaw (x 0) * ∏ j : Fin r, sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1))) •
        Measure.pi (fun j : Fin r => expMeasure (-sourceCtmcGenerator rate S.transition (x j.val) (x j.val))) := by
  rw [sourceCtmc_actual_finite_run_mixture S A hA rate hr hlaw hi hZA hnonexplosion x r hxy]
  let p : Fin r → unitInterval := fun j => sourceCtmcExitSuccess S.transition S.transition_row_sum (x j.val)
  let c := S.initialLaw (x 0) * ∏ j : Fin r, sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1))
  have hfactor (m : Fin r → ℕ) :
      S.initialLaw (x 0) * ∏ j ∈ Finset.range r,
        (S.transition (x j) (x j) ^ sourceCtmcExtendRunCounts m j * S.transition (x j) (x (j+1))) =
      c * ∏ j : Fin r, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hprod : (∏ j : Fin r, S.transition (x j.val) (x j.val) ^ sourceCtmcExtendRunCounts m j.val *
        S.transition (x j.val) (x (j.val+1))) =
        ∏ j : Fin r, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ)) *
          sourceCtmcDiscreteExitRow S.transition (x j.val) (x (j.val+1)) := by
      apply Finset.prod_congr rfl
      intro j _
      have hg := sourceCtmc_geometric_exit_atom_factor S.transition S.transition_row_sum (x j.val)
        (hnonabs j.val j.isLt) (m j) (x (j.val+1))
      rw [geometricMeasure_singleton (sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum
        (x j.val) (hnonabs j.val j.isLt)),ite_eq_right (hxy j.val j.isLt)] at hg
      simpa [p,sourceCtmcExtendRunCounts,j.isLt] using hg.symm
    rw [hprod,Finset.prod_mul_distrib]
    dsimp only [c]
    ac_rfl
  simp_rw [hfactor,mul_smul]
  rw [sourceCtmc_sum_smul]
  have hm := sourceCtmc_finite_geometric_gamma_mixture r p (fun j => rate (x j.val))
    (fun j => sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum (x j.val) (hnonabs j.val j.isLt))
    (fun j => hr (x j.val))
  rw [hm]
  rw [← mul_smul]
  apply congrArg (fun M : Measure (Fin r → ℝ) => c • M)
  refine congrArg Measure.pi (funext fun j => ?_)
  rw [sourceCtmcGenerator_exit_rate rate S.transition S.transition_row_sum]

end ProSto.Poisson
