import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The finite-dimensional TLC assembly: independent scalar block limits
have the corresponding joint limit. Independence is used on each actual
row, rather than inferred from marginal convergence. -/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology
noncomputable section
namespace ProSto.Brownian

theorem donsker_independent_joint_limit {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (hi : ∀ n, iIndepFun (X n) P) (hY : iIndepFun Y Q)
    (hlim : ∀ i, TendstoInDistribution (fun n => X n i) atTop (Y i) (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => toLp 2 (fun i => X n i ω)) atTop
      (fun ω => toLp 2 (fun i => Y i ω)) (fun _ => P) Q := by
  have hm (n : ℕ) (i : ι) := (hlim i).forall_aemeasurable n
  have hYm (i : ι) := (hlim i).aemeasurable_limit
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (by fun_prop : Measurable (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr (hm n))
  · exact (by fun_prop : Measurable (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hYm)
  · intro t
    simp only [(iIndepFun_iff_charFun_pi (hm _)).mp (hi _),
      (iIndepFun_iff_charFun_pi hYm).mp hY]
    exact tendsto_finset_prod _ (fun i _ => (hlim i).tendsto_charFun (t i))

end ProSto.Brownian
