import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.GreenPotentialFirstHit

/-! Archived table cell ch-markov.tex:838: G(x,y)=E^x(N_y).
The nonnegative occupation count includes time zero and may be infinite.
The source proof is Tonelli followed by the actual chain's derived marginals;
there is no recurrence, transience, or first-hit assumption. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem occupationMean_eq_sum_marginals
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure Ω) (X : Ω → ℕ → E) (hX : ∀ n, Measurable (fun ω => X ω n)) (y : E) :
    (∫⁻ ω, ∑' n : ℕ, if X ω n=y then (1 : ℝ≥0∞) else 0 ∂P) =
      ∑' n : ℕ, P {ω | X ω n=y} := by
  have hEvent (n : ℕ) : MeasurableSet {ω | X ω n=y} :=
    (measurableSet_singleton y).preimage (hX n)
  have hTerm (n : ℕ) : Measurable (fun ω => if X ω n=y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (hEvent n) measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hTerm n).aemeasurable)]
  apply tsum_congr
  intro n
  have he : (fun ω => if X ω n=y then (1 : ℝ≥0∞) else 0) =
      {ω | X ω n=y}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [Set.indicator]
  rw [he, lintegral_indicator (hEvent n)]
  simp

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The source Green/occupation identity on the genuine canonical chain,
from arbitrary countable stochastic transition rows. No finite-mean premise. -/
theorem canonical_Green_eq_totalVisitMean_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x y : E) :
    kernelGreenPotential K x y =
      ∫⁻ ω, ∑' n : ℕ, if ω n=y then (1 : ℝ≥0∞) else 0
        ∂(canonicalSourceLawFrom K hK x).measure := by
  rw [occupationMean_eq_sum_marginals _ (fun ω : ℕ → E => ω) (fun n => measurable_pi_apply n) y]
  unfold kernelGreenPotential
  exact tsum_congr (fun n => (canonicalSourceLawFrom_marginal K hK x n y).symm)

/-- Literal G(x,y)=E^x(N_y) for a primitive source chain on any probability
space, with the course's P^x initial-state convention. The count is the actual
sum of all original coordinate indicators, including time zero. -/
theorem sourceMarkov_Green_eq_totalVisitMean_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0) :
    kernelGreenPotential S.transition x y =
      ∫⁻ ω, ∑' n : ℕ, if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0 ∂S.measure := by
  rw [occupationMean_eq_sum_marginals S.measure S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) y]
  unfold kernelGreenPotential
  apply tsum_congr
  intro n
  simpa [hstart] using (sourceMarkovProcess_marginal S n y).symm

end ProSto.Markov
