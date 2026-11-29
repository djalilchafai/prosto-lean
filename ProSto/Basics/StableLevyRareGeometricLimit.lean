import ProSto.Poisson.GeoExpSourceLawConvergence
import ProSto.Poisson.BernoulliPoissonSourceRareEventPowers

/-! The actual geometric waiting-law contraction with all natural rows
and probabilities in the closed unit interval. Strict positivity and the
upper bound p_n<1 are derived eventually from n*p_n→rate>0. Finite
exceptional rows use Mathlib's total geometric law; no waiting-time law
is asserted at a zero-success row. The weak-limit target is unchanged. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_rare_probability_eventually_interior (p : ℕ → unitInterval)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ)*(p n : ℝ)) atTop (𝓝 rate)) :
    ∀ᶠ n in atTop, (0 : ℝ) < p n ∧ (p n : ℝ) < 1 := by
  have hz := ProSto.Poisson.sourceRareEvent_probability_zero id p rate tendsto_id hnp
  filter_upwards [hnp.eventually (Ioi_mem_nhds hrate),hz.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))] with n hn hp1
  refine ⟨?_,hp1⟩
  by_contra hp
  have hzero : (p n : ℝ) = 0 := le_antisymm (le_of_not_gt hp) (p n).property.1
  change (0 : ℝ) < (n : ℝ)*(p n : ℝ) at hn
  rw [hzero,MulZeroClass.mul_zero] at hn
  exact lt_irrefl 0 hn

theorem stableLevy_rare_geometric_law_limit (p : ℕ → unitInterval)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ)*(p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n => (ProSto.Poisson.sourceScaledPositiveGeometric (p n) n).toProbabilityMeasure)
      atTop (𝓝 (ProSto.Poisson.sourceExponentialProbabilityLaw rate hrate)) := by
  let half : unitInterval := ⟨1/2,by norm_num⟩
  let q : ℕ → unitInterval := fun n => if (0 : ℝ) < p (n+1) ∧ (p (n+1) : ℝ) < 1 then p (n+1) else half
  have hq (n : ℕ) : (0 : ℝ) < q n ∧ (q n : ℝ) < 1 := by
    dsimp only [q]
    split_ifs with hn
    · exact hn
    · norm_num [half]
  have heq : q =ᶠ[atTop] (fun n => p (n+1)) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (stableLevy_rare_probability_eventually_interior p rate hrate hnp)] with n hn
    exact ite_eq_left hn
  have hmq : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(q n : ℝ)) atTop (𝓝 rate) := by
    apply (hnp.comp (tendsto_add_atTop_nat 1)).congr'
    filter_upwards [heq] with n hn
    simp only [Function.comp_def,Nat.cast_add,Nat.cast_one,hn]
  have hh := ProSto.Poisson.geoexp_contraction_source q (fun n => (hq n).1) (fun n => (hq n).2) rate hrate hmq
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hh.congr'
  filter_upwards [heq] with n hn
  rw [hn]

theorem stableLevy_rare_geometric_zero_row (p : unitInterval) :
    ProSto.Poisson.sourceScaledPositiveGeometric p 0 = Measure.dirac (0 : ℝ) := by
  unfold ProSto.Poisson.sourceScaledPositiveGeometric
  simp only [Nat.cast_zero]
  have he : (fun k : ℕ => ((k : ℝ)+1)/(0 : ℝ)) = (fun _ => (0 : ℝ)) := by funext k;simp
  rw [he,Measure.map_const]
  simp

end ProSto.Basics
