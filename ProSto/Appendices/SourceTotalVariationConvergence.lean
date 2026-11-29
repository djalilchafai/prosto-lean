import ProSto.Appendices.SourceCountableProbabilityMeasures
import ProSto.Appendices.TotalVariationToIntegralConvergence
import ProSto.Appendices.TotalVariationIntegralWeakToPointwise
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The original countable-law convergence equivalences

Source: `ch-appendices.tex:vtcvl`. The source finite-set/tail argument is
already proved for mass functions. Here every mass and normalization is
derived from the original measures, and the fourth condition is actual weak
convergence in Mathlib's space of probability measures, with its transfer to
arbitrary random variables of those prescribed laws.
-/
open MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction
noncomputable section
namespace ProSto.Appendices
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def SourceBoundedIntegralConvergence (μ : Measure E) (μn : ℕ → Measure E) : Prop :=
  ∀ f : E → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ))

theorem sourceTotalVariation_convergence_three (μ : Measure E) (μn : ℕ → Measure E)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (μn n)] :
    (SourceBoundedIntegralConvergence μ μn ↔
      ∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop (𝓝 (μ {x}).toReal)) ∧
    ((∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop (𝓝 (μ {x}).toReal)) ↔
      Tendsto (fun n => sourceTotalVariation (μn n) μ) atTop (𝓝 0)) := by
  have hpoint (hi : SourceBoundedIntegralConvergence μ μn) :
      ∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop (𝓝 (μ {x}).toReal) := by
    apply discreteIntegralConvergence_implies_pointwise
      (sourceProbabilityMass μ) (fun n => sourceProbabilityMass (μn n))
      (fun _ => ENNReal.toReal_nonneg) (sourceProbabilityMass_hasSum μ)
      (fun _ _ => ENNReal.toReal_nonneg) (fun n => sourceProbabilityMass_hasSum (μn n))
    intro f hf
    simpa only [sourceProbabilityMeasure_eq] using hi f hf
  have htv (hp : ∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop
      (𝓝 (μ {x}).toReal)) :
      Tendsto (fun n => sourceTotalVariation (μn n) μ) atTop (𝓝 0) := by
    simp only [sourceTotalVariation_eq_mass]
    exact setSupTotalVariation_tendsto_of_pointwise (sourceProbabilityMass μ)
      (fun n => sourceProbabilityMass (μn n)) (sourceProbabilityMass_hasSum μ)
      (fun _ => ENNReal.toReal_nonneg) (fun n => sourceProbabilityMass_hasSum (μn n))
      (fun _ _ => ENNReal.toReal_nonneg) hp
  have htests (ht : Tendsto (fun n => sourceTotalVariation (μn n) μ) atTop (𝓝 0)) :
      SourceBoundedIntegralConvergence μ μn := by
    intro f ⟨C, hf⟩
    have hh := setSupTotalVariation_tendsto_zero_implies_integral_tendsto
      (sourceProbabilityMass μ) (fun n => sourceProbabilityMass (μn n))
      (fun _ => ENNReal.toReal_nonneg) (sourceProbabilityMass_hasSum μ)
      (fun _ _ => ENNReal.toReal_nonneg) (fun n => sourceProbabilityMass_hasSum (μn n))
      (by simpa only [sourceTotalVariation_eq_mass] using ht)
      f (le_max_right C 0) (fun x => (hf x).trans (le_max_left C 0))
    simpa only [sourceProbabilityMeasure_eq] using hh
  exact ⟨⟨hpoint, fun hp => htests (htv hp)⟩, ⟨htv, fun ht => hpoint (htests ht)⟩⟩

variable [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

omit [Countable E] [MeasurableSingletonClass E] in
/-- On the source discrete topology all bounded functions are continuous,
so the convergence criterion is actual weak convergence of probability laws. -/
theorem sourceTotalVariation_convergence_weak (μ : Measure E) (μn : ℕ → Measure E)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (μn n)] :
    SourceBoundedIntegralConvergence μ μn ↔
      Tendsto (fun n => (μn n).toProbabilityMeasure) atTop
        (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro hh f
    exact hh f ⟨‖f‖, fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩
  · intro hh f ⟨C, hf⟩
    let F : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f
      continuous_of_discreteTopology C (fun x => by simpa only [Real.norm_eq_abs] using hf x)
    exact hh F

omit [Countable E] [MeasurableSingletonClass E] in
/-- Original variables on any probability space converge in law exactly
when their prescribed countable laws satisfy the preceding conditions. -/
theorem sourceTotalVariation_convergence_randomVariables
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) (μn : ℕ → Measure E)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (μn n)]
    (Xn : ℕ → Ω → E) (hXn : ∀ n, Measurable (Xn n))
    (hlaw : ∀ n, P.map (Xn n) = μn n) :
    SourceBoundedIntegralConvergence μ μn ↔
      (∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, f (Xn n ω) ∂P) atTop
        (𝓝 (∫ x, f x ∂μ))) := by
  rw [sourceTotalVariation_convergence_weak,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  have he (f : E →ᵇ ℝ) (n : ℕ) :
      (∫ x, f x ∂μn n) = ∫ ω, f (Xn n ω) ∂P := by
    rw [← hlaw n]
    exact integral_map (hXn n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  constructor
  · intro hh f
    simpa only [Measure.coe_toProbabilityMeasure, he] using hh f
  · intro hh f
    simpa only [Measure.coe_toProbabilityMeasure, he] using hh f

/-- The four numbered source conditions are equivalent for any sequence of
original variables with the prescribed laws. No coupling of the limit law
with these variables is required. -/
theorem vtcvl_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) (μn : ℕ → Measure E)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (μn n)]
    (Xn : ℕ → Ω → E) (hXn : ∀ n, Measurable (Xn n))
    (hlaw : ∀ n, P.map (Xn n) = μn n) :
    (SourceBoundedIntegralConvergence μ μn ↔
      ∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop (𝓝 (μ {x}).toReal)) ∧
    ((∀ x, Tendsto (fun n => (μn n {x}).toReal) atTop (𝓝 (μ {x}).toReal)) ↔
      Tendsto (fun n => sourceTotalVariation (μn n) μ) atTop (𝓝 0)) ∧
    (SourceBoundedIntegralConvergence μ μn ↔
      ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, f (Xn n ω) ∂P) atTop
        (𝓝 (∫ x, f x ∂μ))) := by
  exact ⟨(sourceTotalVariation_convergence_three μ μn).1,
    (sourceTotalVariation_convergence_three μ μn).2,
    sourceTotalVariation_convergence_randomVariables P μ μn Xn hXn hlaw⟩

end ProSto.Appendices
