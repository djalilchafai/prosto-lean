import ProSto.Markov.FiniteKernelGeometricAllTimes

/-! Full active source `cv-aper-exp-fini`, ch-markov.tex:3790–3880.
The proof uses the actual independent product of the positive block kernel,
its fixed-point hitting tail, meeting contribution cancellation, then source
Markov contraction for the remainder. The interior rate 1−ε²/2 also handles
the literal one-state boundary ε=1. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def finiteKernelWorstRowTotalVariation (K : E → E → ℝ) (μ : Measure E) (z : E) (n : ℕ) : ℝ :=
  Finset.univ.sup' ⟨z,Finset.mem_univ z⟩
    (fun x => ProSto.Appendices.sourceTotalVariation (transitionRowMeasure (countableKernelPower (realKernelENN K) n) x) μ)

theorem sourceKernelLawMeasure_dirac_row (K : E → E → ℝ≥0∞) (x : E) (n : ℕ) :
    sourceKernelLawMeasure K (Measure.dirac x) n=transitionRowMeasure (countableKernelPower K n) x := by
  apply Measure.ext_of_singleton
  intro y
  rw [sourceKernelLawMeasure_singleton,source_transitionRowMeasure_singleton,tsum_eq_single x]
  · simp
  · intro w hw
    simp [hw,Ne.symm hw]

/-- Original finite-kernel constants are selected before the invariant law
and the initial law. The source's literal worst-row maximum and decay hold. -/
theorem cv_aper_exp_fini_full_source_theorem (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r : ℕ,0<r ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      Tendsto (fun n : ℕ => ρ^(n/r)) atTop (𝓝 0) ∧
      ∀ (μ : Measure E),IsProbabilityMeasure μ →
        InvariantENNWeight (realKernelENN K) (fun x => μ {x}) →
        (∀ (ν : Measure E),IsProbabilityMeasure ν → ∀ n,
          ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n) μ≤ρ^(n/r)) ∧
        (∀ n,finiteKernelWorstRowTotalVariation K μ z n≤ρ^(n/r)) ∧
        Tendsto (finiteKernelWorstRowTotalVariation K μ z) atTop (𝓝 0) := by
  obtain ⟨r,hr,ε,hε0,hε1,hmin,_⟩ := finiteSource_positive_block_minimum K hK hrow hirr z haper
  let ρ := 1-ε^2/2
  have hεsq : ε^2≤1 := pow_le_one₀ hε0.le hε1
  have hρ0 : 0<ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ<1 := by have hp := sq_pos_of_pos hε0; dsimp [ρ]; linarith
  have hq0 : 0≤1-ε^2 := sub_nonneg.mpr hεsq
  have hqρ : 1-ε^2≤ρ := by dsimp [ρ]; nlinarith [sq_nonneg ε]
  have ht := finiteKernel_geometric_quotient_tendsto ρ hρ0.le hρ1 r hr
  refine ⟨r,hr,ρ,hρ0,hρ1,ht,?_⟩
  intro μ hμ hInv
  letI := hμ
  have hb (ν : Measure E) (hν : IsProbabilityMeasure ν) (n : ℕ) :
      ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n) μ≤ρ^(n/r) :=
    (finiteKernel_positive_block_all_times K hK hrow r ε hε0.le hε1 hmin μ hμ hInv ν hν z n).trans
      (pow_le_pow_left₀ hq0 hqρ _)
  have hm (n : ℕ) : finiteKernelWorstRowTotalVariation K μ z n≤ρ^(n/r) := by
    apply Finset.sup'_le
    intro x _
    rw [← sourceKernelLawMeasure_dirac_row]
    exact hb (Measure.dirac x) inferInstance n
  have hn (n : ℕ) : 0≤finiteKernelWorstRowTotalVariation K μ z n := by
    haveI : IsProbabilityMeasure (transitionRowMeasure (countableKernelPower (realKernelENN K) n) z) :=
      transitionRowMeasure_isProbability _ (sourceKernelPower_row_sum _ (sourcePeriodENN_rows K hK hrow) n) z
    apply le_trans _ (Finset.le_sup' (fun x => ProSto.Appendices.sourceTotalVariation
      (transitionRowMeasure (countableKernelPower (realKernelENN K) n) x) μ) (Finset.mem_univ z))
    rw [ProSto.Appendices.sourceTotalVariation_attained]
    exact abs_nonneg _
  exact ⟨hb,hm,squeeze_zero hn hm ht⟩

/-- The same original-kernel constants bound every original primitive chain
on arbitrary Ω, via its actual initial law and actual time marginals. -/
theorem sourceMarkov_cv_aper_exp_fini_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1)
    (htransition : S.transition=realKernelENN K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    ∃ r : ℕ,0<r ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      (∀ n,ProSto.Appendices.sourceTotalVariation
        (Measure.map (fun ω => S.trajectory ω n) S.measure) μ≤ρ^(n/r)) ∧
      Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
        (Measure.map (fun ω => S.trajectory ω n) S.measure) μ) atTop (𝓝 0) := by
  letI := S.probability
  letI := hμ
  obtain ⟨r,hr,ρ,hρ0,hρ1,ht,h⟩ := cv_aper_exp_fini_full_source_theorem K hK hrow hirr z haper
  have hb (n : ℕ) : ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω n) S.measure) μ≤ρ^(n/r) := by
    rw [sourceMarkov_timeLaw_eq_initialAction,htransition]
    exact (h μ hμ hInv).1 _ inferInstance n
  refine ⟨r,hr,ρ,hρ0,hρ1,hb,squeeze_zero (fun n => ?_) hb ht⟩
  rw [ProSto.Appendices.sourceTotalVariation_attained]
  exact abs_nonneg _

end ProSto.Markov
