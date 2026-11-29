import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.PpsSourceLongTimeStrongLaw

/-! Actual random claim sum in examen-prosto-2025-2026.tex:126–129.
The source iid strong law is composed with the actual unbounded arrival count;
no independence of the random index is needed for this almost-sure step. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Poisson

def insuranceCompoundPoissonSum (E X : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (sourcePoissonCount (fun j => E j ω) t), X i ω

theorem insuranceCompoundPoissonSum_measurable
    {Ω : Type*} [MeasurableSpace Ω] (E X : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i)) (t : ℝ≥0) :
    Measurable (insuranceCompoundPoissonSum E X t) := by
  let F : ℕ × Ω → ℝ := fun p => ∑ i ∈ Finset.range p.1, X i p.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_sum (Finset.range n) (fun i _ => hX i)
  exact hF.comp (((measurable_sourcePoissonCount t).comp
    (measurable_pi_iff.mpr hE)).prodMk measurable_id)

theorem insuranceCompoundPoisson_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hwait : ∀ i, HasLaw (E i) (expMeasure rate) P) (hiE : iIndepFun E P)
    (hiX : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => insuranceCompoundPoissonSum E X t ω / (t : ℝ))
      atTop (𝓝 ((∫ ω, X 0 ω ∂P) * rate)) := by
  filter_upwards [(ProSto.Martingales.iidStrongLaw_reverse_source X hX hiX hident hInt).1,
    sourcePoisson_count_strongLaw P E hE rate hr hwait hiE,
    sourcePoisson_clock_good_ae P E rate hr hwait hiE] with ω hXlim hNlim hGood
  let N : ℝ≥0 → ℕ := fun t => sourcePoissonCount (fun i => E i ω) t
  have hN : Tendsto N atTop atTop :=
    sourcePoissonCount_tendsto_atTop _ hGood.1 hGood.2
  have hprod := (hXlim.comp hN).mul hNlim
  apply hprod.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with t ht
  dsimp [insuranceCompoundPoissonSum, N] at *
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht))

end ProSto.Poisson
