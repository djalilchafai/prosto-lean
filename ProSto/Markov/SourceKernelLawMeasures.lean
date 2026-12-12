import ProSto.Markov.IndependentMeetingTotalVariationBound
import ProSto.Appendices.SourceTotalVariationConvergence

/-! Source `cv-aper`: the actual countable probability measure νP^n and its
identification with original primitive-chain marginal laws. Stationarity of
μP^n is derived from original invariance, not supplied as a target contract. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def sourceKernelLawMeasure (K : E → E → ℝ≥0∞) (ν : Measure E) (n : ℕ) : Measure E :=
  Measure.sum fun x => ν {x} • transitionRowMeasure (countableKernelPower K n) x

theorem sourceKernelLawMeasure_singleton (K : E → E → ℝ≥0∞) (ν : Measure E) (n : ℕ) (y : E) :
    sourceKernelLawMeasure K ν n {y}=∑' x, ν {x}*countableKernelPower K n x y := by
  rw [sourceKernelLawMeasure,Measure.sum_apply _ (measurableSet_singleton y)]
  simp only [smul_apply,smul_eq_mul,source_transitionRowMeasure_singleton]

theorem sourceKernelLawMeasure_probability (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y=1) (ν : Measure E) (hν : IsProbabilityMeasure ν) (n : ℕ) :
    IsProbabilityMeasure (sourceKernelLawMeasure K ν n) := by
  constructor
  rw [sourceKernelLawMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,smul_eq_mul,transitionRowMeasure_univ,
    sourceKernelPower_row_sum K hK n,mul_one]
  exact probabilityMeasure_atom_sum ν hν

theorem sourceKernelLawMeasure_invariant (K : E → E → ℝ≥0∞) (μ : Measure E)
    (hμ : InvariantENNWeight K (fun x => μ {x})) (n : ℕ) : sourceKernelLawMeasure K μ n=μ := by
  apply Measure.ext_of_singleton
  intro y
  rw [sourceKernelLawMeasure_singleton]
  simp_rw [mul_comm]
  exact invariantENNWeight_kernelPower K (fun x => μ {x}) hμ n y

theorem sourceMarkov_timeLaw_eq_kernelLawMeasure (S : SourceMarkovProcess Ω E) (ν : Measure E)
    (hν : ∀ x, S.initialLaw x=ν {x}) (n : ℕ) :
    Measure.map (fun ω => S.trajectory ω n) S.measure=sourceKernelLawMeasure S.transition ν n := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton y),
    sourceKernelLawMeasure_singleton]
  change S.measure {ω | S.trajectory ω n=y}=_
  rw [sourceMarkovProcess_marginal]
  simp_rw [hν]

/-- Original initial law on arbitrary Ω, rather than a supplied law interface. -/
theorem sourceMarkov_timeLaw_eq_initialAction (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measure.map (fun ω => S.trajectory ω n) S.measure=
      sourceKernelLawMeasure S.transition (Measure.map (fun ω => S.trajectory ω 0) S.measure) n := by
  apply sourceMarkov_timeLaw_eq_kernelLawMeasure
  intro x
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton x)]
  exact (S.initial_atom x).symm

/-- The printed independent-copy coupling gives convergence of νP^n for
arbitrary original ν; its only limit input is the derived finite meeting. -/
theorem sourceKernelLawMeasure_tv_tendsto_of_eventualPositive
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y=1)
    (hpos : ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower K n x y)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight K (fun x => μ {x})) (ν : Measure E) (hν : IsProbabilityMeasure ν) (z : E) :
    Filter.Tendsto (fun n => ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure K ν n) μ)
      Filter.atTop (nhds 0) := by
  let S := sourceMarkovProcess_from_initial_kernel (fun x => ν {x}) (probabilityMeasure_atom_sum ν hν) K hK
  let R := sourceMarkovProcess_from_initial_kernel (fun x => μ {x}) (probabilityMeasure_atom_sum μ hμ) K hK
  have hSK : S.transition = K := rfl
  have hRK : R.transition = K := rfl
  have hh := independentMeeting_totalVariation_tendsto_zero S R (hRK.trans hSK.symm) hpos μ hμ hInv z
  have hs (n : ℕ) : Measure.map (fun ω => S.trajectory ω n) S.measure=sourceKernelLawMeasure K ν n :=
    sourceMarkov_timeLaw_eq_kernelLawMeasure S ν (fun _ => rfl) n
  have hr (n : ℕ) : Measure.map (fun ω => R.trajectory ω n) R.measure=μ :=
    (sourceMarkov_timeLaw_eq_kernelLawMeasure R μ (fun _ => rfl) n).trans
      (sourceKernelLawMeasure_invariant K μ hInv n)
  simpa only [hs,hr] using hh

end ProSto.Markov
