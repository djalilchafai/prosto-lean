import ProSto.Poisson.SourceCtmcComparisonTable
import ProSto.Poisson.SourceCtmcExplosiveTrajectoryLaw

/-! Repair of stage poisson-ctmc-comparison-table-s6 (ch-poisson.tex 2005–2041, table
`tab:discr-cont`):
* row 9, discrete column: `𝔼 f(X_n) = νPⁿf` for every bounded real `f` (summable family over
  pairs, Bochner integral);
* row 4, continuous column: for the possibly EXPLOSIVE original construction
  `SourceCtmcRawConstruction` (no non-explosion assumption), the explosion time `T_∞` is a
  measurable `[0,+∞]`-valued random variable, almost surely equal to the supremum of the jump
  times `S_n` and to the supremum of the clock times `T_n`. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Row 9, discrete column, bounded real test functions: for every bounded `f : E → ℝ`, the family
`ν(x)Pⁿ(x,y)f(y)` is summable over `E × E` and `𝔼 f(X_n) = ∑_{x,y} ν(x)Pⁿ(x,y)f(y)`. -/
theorem source_table_discrete_expectation_bounded (S : SourceMarkovProcess Ω E) (n : ℕ)
    (f : E → ℝ) (hf : ∃ M, ∀ y, |f y| ≤ M) :
    Summable (fun p : E × E =>
      (S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2).toReal * f p.2) ∧
    ∫ ω, f (S.trajectory ω n) ∂S.measure =
      ∑' p : E × E, (S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2).toReal * f p.2 := by
  let := S.probability
  obtain ⟨M, hM⟩ := hf
  have hXm := sourceMarkovProcess_coordinate_measurable S n
  have hsingle (y : E) : (S.measure.map (fun ω => S.trajectory ω n)) {y} =
      ∑' x, S.initialLaw x * countableKernelPower S.transition n x y := by
    rw [Measure.map_apply hXm (measurableSet_singleton y)]
    exact sourceMarkovProcess_marginal S n y
  have htot : (∑' p : E × E, S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2) = 1 := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    simp_rw [← hsingle]
    have h1 := lintegral_countable' (μ := S.measure.map (fun ω => S.trajectory ω n))
      (fun _ => (1 : ℝ≥0∞))
    rw [lintegral_const, Measure.map_apply hXm MeasurableSet.univ, preimage_univ,
      measure_univ] at h1
    simpa using h1.symm
  set a : E × E → ℝ := fun p => (S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2).toReal
  have hfin (p : E × E) : S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2 ≠ ∞ :=
    ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
      (htot ▸ ENNReal.le_tsum (f := fun p : E × E =>
        S.initialLaw p.1 * countableKernelPower S.transition n p.1 p.2) p)
  have ha : Summable a := ENNReal.summable_toReal (by rw [htot]; exact ENNReal.one_ne_top)
  have hs : Summable (fun p : E × E => a p * f p.2) := by
    refine Summable.of_norm_bounded (g := fun p => a p * M) (ha.mul_right M) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hM _) ENNReal.toReal_nonneg
  refine ⟨hs, ?_⟩
  have hint : Integrable f (S.measure.map (fun ω => S.trajectory ω n)) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable M
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)
  rw [← integral_map hXm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_countable hint]
  have hswap : (∑' p : E × E, a p * f p.2) = ∑' q : E × E, a (q.2, q.1) * f q.1 :=
    ((Equiv.prodComm E E).tsum_eq (fun p => a p * f p.2)).symm
  have hs' : Summable (fun q : E × E => a (q.2, q.1) * f q.1) :=
    (Equiv.prodComm E E).summable_iff.2 hs
  rw [hswap, hs'.tsum_prod' (fun y => hs'.prod_factor y)]
  apply tsum_congr; intro y
  rw [measureReal_def, hsingle, ENNReal.tsum_toReal_eq (fun x => hfin (x, y)), smul_eq_mul,
    ← tsum_mul_right]

/-- Row 4, continuous column («Temps d'explosion `T_∞` à valeurs dans `[0,+∞]`»), for the possibly
explosive original construction (no non-explosion assumption): `T_∞ = ∑_k E_k` is a measurable
`ℝ≥0∞`-valued random variable; almost surely it equals `sup_n S_n` (supremum of the jump times,
`S_n = ∞` after absorption) and `sup_n T_n` (supremum of the clock times `T_n = E_0+⋯+E_{n-1}`). -/
theorem source_table_explosion_time_raw (C : SourceCtmcRawConstruction Ω E) :
    Measurable C.explosionTime ∧
    (∀ᵐ ω ∂C.chain.measure,
      (⨆ n, sourceCtmcActualEmbeddedTime C.chain C.waits n ω) = C.explosionTime ω) ∧
    (∀ᵐ ω ∂C.chain.measure, C.explosionTime ω = ⨆ k, ENNReal.ofReal (sourcePoissonArrival
      (fun j => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits j ω) k)) := by
  let := C.chain.probability
  have hZ : ∀ k, Measurable (fun ω => C.chain.trajectory ω k) := fun k =>
    sourceMarkovProcess_coordinate_measurable C.chain k
  refine ⟨?_, ?_, ?_⟩
  · unfold SourceCtmcRawConstruction.explosionTime nonExplosionTotalTime nonExplosionPartialTime
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
      sourceCtmcHolding_measurable _ hZ _ C.measurable_waits k
  · filter_upwards [sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
      C.waits C.rate C.rate_pos C.wait_law, C.rows_diverge_ae] with ω hp hrow
    have h := C.markSup_eq_explosion ω hp hrow
    unfold sourceCtmcMarkSup at h
    simp_rw [show ∀ n, sourceCtmcMarkTime (C.marks ω n) =
      sourceCtmcActualEmbeddedTime C.chain C.waits n ω from fun n =>
        sourceCtmcMark_time_raw C.chain C.waits n ω] at h
    exact h
  · filter_upwards [sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
      C.waits C.rate C.rate_pos C.wait_law] with ω hp
    exact sourceCtmc_explosion_eq_iSup (fun k ω => C.chain.trajectory ω k) C.waits ω (fun k => (hp k).le)

end ProSto.Poisson
