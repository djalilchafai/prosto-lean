import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import ProSto.Appendices.SourceCountableProbabilityMeasures

/-! The probability laws on a countable discrete state space are represented
by nonnegative `ℓ¹` masses with total mass one. This module proves that this
set is closed and convex, hence complete in the `ℓ¹` metric, as asserted in
`ch-appendices.tex:14–21`. -/
open scoped lp
open MeasureTheory
noncomputable section
namespace ProSto.Appendices

def sourceCountableProbabilityMassSet (α : Type*) : Set ℓ¹(α, ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ (∑' x, f x) = 1}

theorem sourceCountableProbabilityMassSet_isClosed (α : Type*) :
    IsClosed (sourceCountableProbabilityMassSet α) := by
  have hnonneg : IsClosed {f : ℓ¹(α, ℝ) | ∀ x, 0 ≤ f x} := by
    rw [show {f : ℓ¹(α, ℝ) | ∀ x, 0 ≤ f x} =
      ⋂ x, {f : ℓ¹(α, ℝ) | 0 ≤ f x} by ext f; simp]
    exact isClosed_iInter fun x =>
      isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : α => ℝ) 1 x).continuous
  have hsum : IsClosed {f : ℓ¹(α, ℝ) | (∑' x, f x) = 1} := by
    exact isClosed_singleton.preimage (lp.tsumCLM ℝ α ℝ).continuous
  have hrepr : sourceCountableProbabilityMassSet α =
      {f : ℓ¹(α, ℝ) | ∀ x, 0 ≤ f x} ∩
        {f : ℓ¹(α, ℝ) | (∑' x, f x) = 1} := by
    ext f
    rfl
  rw [hrepr]
  exact hnonneg.inter hsum

theorem sourceCountableProbabilityMassSet_convex (α : Type*) :
    Convex ℝ (sourceCountableProbabilityMassSet α) := by
  rw [convex_iff_add_mem]
  intro f hf g hg a b ha hb hab
  change (∀ x, 0 ≤ (a • f + b • g) x) ∧
    (∑' x, (a • f + b • g) x) = 1
  constructor
  · intro x
    change 0 ≤ a * f x + b * g x
    exact add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hg.1 x))
  · have hsum : (lp.tsumCLM ℝ α ℝ) (a • f + b • g) = 1 := by
      rw [map_add, map_smul, map_smul]
      change a * (∑' x, f x) + b * (∑' x, g x) = 1
      rw [hf.2, hg.2]
      nlinarith
    simpa only [lp.tsumCLM_apply] using hsum

theorem sourceCountableProbabilityMassSet_completeSpace (α : Type*) :
    CompleteSpace {f : ℓ¹(α, ℝ) // f ∈ sourceCountableProbabilityMassSet α} := by
  exact (sourceCountableProbabilityMassSet_isClosed α).completeSpace_coe

private theorem sourceProbabilityMass_memℓp
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E)
    [MeasureTheory.IsProbabilityMeasure μ] :
    Memℓp (sourceProbabilityMass μ) 1 := by
  have hmass := sourceProbabilityMass_hasSum μ
  have hnorm : Summable (fun x => ‖sourceProbabilityMass μ x‖) := by
    simpa only [Real.norm_eq_abs] using hmass.summable.abs
  apply memℓp_gen
  simpa using hnorm

/-- An original probability measure gives an element of the closed `ℓ¹`
probability-mass set; its normalization is derived from the measure. -/
noncomputable def sourceProbabilityMeasureToMassL1
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E)
    [MeasureTheory.IsProbabilityMeasure μ] : ℓ¹(E, ℝ) :=
  ⟨sourceProbabilityMass μ, sourceProbabilityMass_memℓp μ⟩

theorem sourceProbabilityMeasureToMassL1_mem
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E)
    [MeasureTheory.IsProbabilityMeasure μ] :
    sourceProbabilityMeasureToMassL1 μ ∈ sourceCountableProbabilityMassSet E := by
  change (∀ x, 0 ≤ sourceProbabilityMass μ x) ∧
    (∑' x, sourceProbabilityMass μ x) = 1
  exact ⟨fun _ => ENNReal.toReal_nonneg,
    (sourceProbabilityMass_hasSum μ).tsum_eq⟩

/-- Conversely, every vector in the source `ℓ¹` probability-mass set induces
an actual probability measure on the original countable discrete space. -/
theorem sourceProbabilityMassSet_gives_probabilityMeasure
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (f : ℓ¹(E, ℝ))
    (hf : f ∈ sourceCountableProbabilityMassSet E) :
    MeasureTheory.IsProbabilityMeasure (countableProbabilityMeasure f) := by
  change (∀ x, 0 ≤ f x) ∧ (∑' x, f x) = 1 at hf
  have hsum : HasSum f 1 := by
    apply (Memℓp.summable_of_one f.2).hasSum_iff.mpr
    exact hf.2
  exact countableProbabilityMeasure_isProbability f hf.1 hsum

theorem sourceProbabilityMassSet_measure_recovers_mass
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (f : ℓ¹(E, ℝ))
    (hf : f ∈ sourceCountableProbabilityMassSet E) (x : E) :
    sourceProbabilityMass (countableProbabilityMeasure f) x = f x := by
  change (countableProbabilityMeasure f {x}).toReal = f x
  rw [countableProbabilityMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single x]
  · simp [ENNReal.toReal_ofReal (hf.1 x)]
  · intro y hy
    simp [hy]

end ProSto.Appendices
