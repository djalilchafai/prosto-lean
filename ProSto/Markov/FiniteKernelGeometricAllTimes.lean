import ProSto.Markov.IndependentKernelLawGeometricBound
import ProSto.Markov.FinitePositiveBlockMinimum

/-! Original block estimate and source contraction recover every integer
n=(n/r)r+n%r, with explicit strictly interior rate also for one-state chains. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem finiteKernel_positive_block_geometric_bound (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (r : ℕ) (ε : ℝ) (hε0 : 0≤ε) (hε1 : ε≤1)
    (hmin : ∀ x y,ε≤realKernelPower K r x y)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (z : E) (n : ℕ) :
    ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν (r*n)) μ≤(1-ε^2)^n := by
  let A := countableKernelPower (realKernelENN K) r
  have hA : ∀ x,∑' y,A x y=1 := sourceKernelPower_row_sum _ (sourcePeriodENN_rows K hK hrow) r
  have hAi : InvariantENNWeight A (fun x => μ {x}) := invariantENNWeight_kernelPower _ _ hInv r
  have hAe : ∀ x y,ENNReal.ofReal ε≤A x y := by
    intro x y
    rw [show A x y=ENNReal.ofReal (realKernelPower K r x y) from
      (ofReal_realKernelPower_eq_countableKernelPower K hK
        (realKernelPower_bounds_and_convolution_summable K hK hrow).2 r x y).symm]
    exact ENNReal.ofReal_le_ofReal (hmin x y)
  have hh := sourceKernelLawMeasure_uniform_geometric_bound A hA (ENNReal.ofReal ε) hAe μ hμ hAi ν hν z n
  rw [sourceKernelLawMeasure_power_sampled] at hh
  have he : (ENNReal.ofReal ε)^2≤1 := by
    apply pow_le_one₀ bot_le
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hε1
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_sub_of_le he ENNReal.one_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofReal hε0] using hh

theorem finiteKernel_positive_block_all_times (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (r : ℕ) (ε : ℝ) (hε0 : 0≤ε) (hε1 : ε≤1)
    (hmin : ∀ x y,ε≤realKernelPower K r x y)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (z : E) (n : ℕ) :
    ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n) μ≤(1-ε^2)^(n/r) := by
  let η := sourceKernelLawMeasure (realKernelENN K) ν (r*(n/r))
  have hη : IsProbabilityMeasure η := sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν hν _
  have hc := finiteSourceKernelLawMeasure_TV_contraction K hK hrow η μ hη hμ (n%r)
  rw [sourceKernelLawMeasure_invariant _ μ hInv] at hc
  change ProSto.Appendices.sourceTotalVariation
    (sourceKernelLawMeasure (realKernelENN K) (sourceKernelLawMeasure (realKernelENN K) ν (r*(n/r))) (n%r)) μ≤_ at hc
  rw [sourceKernelLawMeasure_compose] at hc
  have hn : r*(n/r)+n%r=n := by simpa only [Nat.add_comm] using Nat.mod_add_div n r
  rw [hn] at hc
  exact hc.trans (finiteKernel_positive_block_geometric_bound K hK hrow r ε hε0 hε1 hmin μ hμ hInv ν hν z (n/r))

theorem finiteKernel_geometric_quotient_tendsto (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1)
    (r : ℕ) (hr : 0<r) : Tendsto (fun n : ℕ => ρ^(n/r)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n/r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N*r,fun n hn => (Nat.le_div_iff_mul_le hr).mpr hn⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp ht

end ProSto.Markov
