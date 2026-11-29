import ProSto.Markov.SourceMeasureTotalVariationContraction

/-! A probability-law limit of a single row of the kernel powers is invariant. -/
open MeasureTheory Filter ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem convergent_kernel_row_is_invariant (K : E → E → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (x : E) (μ : Measure E) [IsProbabilityMeasure μ] :
    let Q := realKernelENN K
    let row := fun n => transitionRowMeasure (countableKernelPower Q n) x
    (∀ n, row (n+1) = sourceKernelLawMeasure Q (row n) 1) ∧
    ((∀ y, Tendsto (fun n => (row n {y}).toReal) atTop (𝓝 (μ {y}).toReal)) →
      chapterInvariantMeasure Q μ) := by
  intro Q row
  have eq (n) : row n = sourceKernelLawMeasure Q (Measure.dirac x) n := by
    apply Measure.ext_of_singleton
    intro y
    rw [sourceKernelLawMeasure_singleton,tsum_eq_single x]
    · simp [row,source_transitionRowMeasure_singleton]
    · intro w hw
      simp [Ne.symm hw]
  have step (n) : row (n+1) = sourceKernelLawMeasure Q (row n) 1 := by
    rw [eq (n+1),eq n,sourceKernelLawMeasure_compose]
  refine ⟨step,?_⟩
  intro h
  let ν := sourceKernelLawMeasure Q μ 1
  letI : IsProbabilityMeasure ν := sourceKernelLawMeasure_probability Q (sourcePeriodENN_rows K hn hr) μ inferInstance 1
  letI : ∀ n, IsProbabilityMeasure (row n) := fun n =>
    transitionRowMeasure_isProbability _ (sourceKernelPower_row_sum Q (sourcePeriodENN_rows K hn hr) n) x
  have tv := (sourceTotalVariation_convergence_three μ row).2.mp h
  have adv : Tendsto (fun n => sourceTotalVariation (row (n+1)) ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (sourceTotalVariation_mem_Icc _ _).1) _ tv
    intro n
    rw [step]
    exact (source_measure_tv_contraction_steps K hn hr (row n) μ).1
  have masses := (sourceTotalVariation_convergence_three ν (fun n => row (n+1))).2.mpr adv
  have fix : ν = μ := by
    apply Measure.ext_of_singleton
    intro y
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ _)).mp
    exact tendsto_nhds_unique (masses y) ((h y).comp (tendsto_add_atTop_nat 1))
  exact (invariant_measure_balance_and_fixed_point Q μ (NeZero.ne μ) (fun _ => measure_ne_top _ _)).2.1.mpr fix

end ProSto.Markov
