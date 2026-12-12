import ProSto.Markov.CvAperFullSourceTheorem

/-! Merging of arbitrary initial laws and the invariant-law substitution. -/
open MeasureTheory Filter ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem doblin_two_law_stationary_substitution (K : E → E → ℝ)
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y,K x y=1) (hi : RealKernelIrreducible K)
    (z : E) (aper : sourceKernelPeriod K z=1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let Q := realKernelENN K
    (∀ ν₁ ν₂ : Measure E, IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      Tendsto (fun n => sourceTotalVariation (sourceKernelLawMeasure Q ν₁ n) (sourceKernelLawMeasure Q ν₂ n))
        atTop (𝓝 0)) ∧
    (∀ n, sourceKernelLawMeasure Q μ n = μ) ∧
    ∀ ν : Measure E, IsProbabilityMeasure ν → Tendsto
      (fun n => sourceTotalVariation (sourceKernelLawMeasure Q ν n) μ) atTop (𝓝 0) := by
  intro Q
  let rows := sourcePeriodENN_rows K hn hr
  have pos := coupling_period_one_eventual_positive K hn hr hi z aper
  have two (ν₁ ν₂ : Measure E) (hp₁ : IsProbabilityMeasure ν₁) (hp₂ : IsProbabilityMeasure ν₂) :
      Tendsto (fun n => sourceTotalVariation (sourceKernelLawMeasure Q ν₁ n) (sourceKernelLawMeasure Q ν₂ n))
        atTop (𝓝 0) := by
    let S := sourceMarkovProcess_from_initial_kernel (fun x => ν₁ {x}) (probabilityMeasure_atom_sum ν₁ hp₁) Q rows
    let R := sourceMarkovProcess_from_initial_kernel (fun x => ν₂ {x}) (probabilityMeasure_atom_sum ν₂ hp₂) Q rows
    have hSQ : S.transition = Q := rfl
    have hRQ : R.transition = Q := rfl
    have t := independentMeeting_totalVariation_tendsto_zero S R (hRQ.trans hSQ.symm) pos μ inferInstance inv z
    have eq₁ (n) := sourceMarkov_timeLaw_eq_kernelLawMeasure S ν₁ (fun _ => rfl) n
    have eq₂ (n) := sourceMarkov_timeLaw_eq_kernelLawMeasure R ν₂ (fun _ => rfl) n
    simp only [eq₁,eq₂] at t
    exact t
  have stationary := sourceKernelLawMeasure_invariant Q μ inv
  exact ⟨two,stationary,fun ν hν => by simpa only [stationary] using (two ν μ hν inferInstance)⟩

end ProSto.Markov
