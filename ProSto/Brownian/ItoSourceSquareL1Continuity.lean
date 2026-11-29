import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Filtration

/-! Genuine L2-to-L1 squaring and original-past L1 conditional expectation.
The continuity needed for quadratic-compensator limits is derived through
Hölder's continuous bilinear map, without coefficient fourth moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {A : Type*} [MeasurableSpace A] (μ : Measure A)

def sourceItoSquareLp (X : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 X X

lemma sourceItoSquareLp_ae (X : Lp ℝ 2 μ) :
    (sourceItoSquareLp μ X : A → ℝ) =ᵐ[μ] (fun a => (X a)^2) := by
  have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := (1 : ℝ≥0∞)) X X
  change (sourceItoSquareLp μ X : A → ℝ) =ᵐ[μ] (fun a => X a*X a) at he
  simpa only [pow_two] using he

lemma sourceItoSquareLp_continuous : Continuous (sourceItoSquareLp μ) := by
  exact ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1).continuous₂.comp
    (continuous_id.prodMk continuous_id)

lemma sourceItoSquareLp_tendsto (X : ℕ → Lp ℝ 2 μ) (L : Lp ℝ 2 μ)
    (hX : Tendsto X atTop (𝓝 L)) :
    Tendsto (fun n => sourceItoSquareLp μ (X n)) atTop (𝓝 (sourceItoSquareLp μ L)) :=
  (sourceItoSquareLp_continuous μ).tendsto L |>.comp hX

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ)

def sourceItoConditionalL1 (t : ℝ≥0) : Lp ℝ 1 P →L[ℝ] Lp ℝ 1 P :=
  condExpL1CLM ℝ (F.le t) P

lemma sourceItoConditionalL1_ae (t : ℝ≥0) (X : Lp ℝ 1 P) :
    (sourceItoConditionalL1 P F t X : Ω → ℝ) =ᵐ[P] P[X | F t] := by
  have hi : Integrable (X : Ω → ℝ) P := (Lp.memLp X).integrable (by norm_num)
  have he := condExp_ae_eq_condExpL1CLM (F.le t) hi
  change (condExpL1CLM ℝ (F.le t) P X : Ω → ℝ) =ᵐ[P] P[X | F t]
  simpa only [Integrable.toL1_coeFn] using he.symm

end
end ProSto.Brownian
