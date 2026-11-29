import ProSto.Poisson.PpsSourceLongTimeStrongLaw
import ProSto.Poisson.PpsSourceLongTimeCentralLimit

/-! Full `pps-lgn-tlc`, ch-poisson.tex:971–996. Starting solely from the
original measurable iid exponential waits, the actual source count satisfies
the almost-sure continuous-time law of large numbers and the stated central
limit theorem. The strong law follows the printed alternative through the
arrival clock; the central limit follows its characteristic-function proof.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace ProSto.Poisson
noncomputable section

theorem pps_lgn_tlc_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ))
      atTop (𝓝 rate)) ∧
    Tendsto (fun t : ℝ≥0 => (P.map (fun ω => Real.sqrt (t : ℝ) *
      ((sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ)-rate))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) :=
  ⟨sourcePoisson_count_strongLaw P E hE rate hr hlaw hind,
    sourcePoisson_count_centralLimit P E hE rate hr hlaw hind⟩

end
end ProSto.Poisson
