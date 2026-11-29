import ProSto.Poisson.SourcePoissonCountingMap
import ProSto.Poisson.GammaIidSumLaw

/-!
# Actual arrival Gamma law, source `stato` clause (ii)

Source: `ch-poisson.tex:768–783,801–802`. The proof uses the printed
induction by convolution of the preceding arrival law with the next
independent exponential wait. The accepted density convolution establishes
that induction from the original iid inputs.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-- The actual (n+1)-st arrival has Gamma(n+1,rate) law. -/
theorem sourcePoisson_arrival_gamma_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) (n+1))
      (gammaMeasure ((n : ℝ)+1) rate) P :=
  hasLaw_partialSum_exp_iid P E rate hr hind hlaw n

end ProSto.Poisson
