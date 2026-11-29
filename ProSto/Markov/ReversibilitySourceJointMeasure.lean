import ProSto.Markov.ReversibilitySourceL2Contraction
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The actual source measure π(x,y)=μ(x)P(x,y), with its two marginals
and reversible symmetry. It supplies absolute integrability for the source
finite-support/dominated-convergence extension of the L2 identity. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceRowKernel (K : E → E → ℝ≥0∞) (_hK : ∀ x, ∑' y, K x y = 1) : Kernel E E where
  toFun := sourceKernelRowMeasure K
  measurable' := measurable_of_countable _

instance sourceRowKernel_markov (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    IsMarkovKernel (sourceRowKernel K hK) :=
  ⟨sourceKernelRowMeasure_probability K hK⟩

def sourceReversibleJointMeasure (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) : Measure (E × E) := μ ⊗ₘ sourceRowKernel K hK

theorem sourceReversibleJointMeasure_singleton (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x y : E) :
    sourceReversibleJointMeasure μ K hK {(x,y)} = μ {x} * K x y := by
  rw [show ({(x,y)} : Set (E × E)) = {x} ×ˢ {y} by ext z; simp [Prod.ext_iff]]
  rw [sourceReversibleJointMeasure, Measure.compProd_apply_prod
    (measurableSet_singleton x) (measurableSet_singleton y), lintegral_singleton]
  change sourceKernelRowMeasure K x {y} * μ {x} = _
  rw [sourceKernelRowMeasure_singleton, mul_comm]

theorem sourceReversibleJointMeasure_fst (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    MeasurePreserving Prod.fst (sourceReversibleJointMeasure μ K hK) μ :=
  ⟨measurable_fst, Measure.fst_compProd μ (sourceRowKernel K hK)⟩

theorem sourceReversibleJointMeasure_swap (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) :
    MeasurePreserving Prod.swap (sourceReversibleJointMeasure μ K hK)
      (sourceReversibleJointMeasure μ K hK) := by
  refine ⟨measurable_swap, ?_⟩
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply measurable_swap (measurableSet_singleton a)]
  have he : Prod.swap ⁻¹' ({a} : Set (E × E)) = {a.swap} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Prod.swap_inj.symm
  rw [he, sourceReversibleJointMeasure_singleton, sourceReversibleJointMeasure_singleton]
  exact hb a.2 a.1

theorem sourceReversibleJointMeasure_snd (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) :
    MeasurePreserving Prod.snd (sourceReversibleJointMeasure μ K hK) μ :=
  (sourceReversibleJointMeasure_fst μ K hK).comp
    (sourceReversibleJointMeasure_swap μ K hK hb)

theorem sourceReversibleJointMeasure_pairing_integrable (μ : Measure E) [SFinite μ]
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K)
    (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : E × E => f z.2 * star (g z.1)) (sourceReversibleJointMeasure μ K hK) := by
  have hfy := hf.comp_measurePreserving (sourceReversibleJointMeasure_snd μ K hK hb)
  have hgx := hg.star.comp_measurePreserving (sourceReversibleJointMeasure_fst μ K hK)
  exact memLp_one_iff_integrable.mp (hfy.mul hgx)

end ProSto.Markov
