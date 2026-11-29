import ProSto.Gaussian.GaussianVectorDefinition
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integrability of every finite product in the source Wick formula

Source: `ch-gaussiennes.tex:wick`. All moments needed by the multilinear
expansion exist; no product moment or integrability contract is an input.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

/-- Hölder and Gaussian scalar moments give every finite linear-form product. -/
theorem wick_linearForm_product_integrable
    {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : HasGaussianLaw X P) (s : Finset ι) (L : ι → E →L[ℝ] ℝ) :
    Integrable (fun ω => ∏ i ∈ s, L i (X ω)) P := by
  classical
  by_cases hs : s = ∅
  · subst s
    simp
  have hc : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hm (i : ι) (_ : i ∈ s) : MemLp (fun ω => L i (X ω)) (s.card : ℝ≥0∞) P :=
    (hX.map_fun (L i)).memLp (by simp)
  have hp := MemLp.fun_prod hm
  have he : (∑ _i ∈ s, (s.card : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.mul_inv_cancel (by simpa using hc) (by simp)]
    simp
  rw [he] at hp
  exact memLp_one_iff_integrable.mp hp

/-- Empty products have expectation one, including zero-dimensional vectors. -/
theorem wick_empty_product_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Fin 0 → Ω → ℝ) :
    (∫ ω, ∏ i : Fin 0, f i ω ∂P) = 1 := by simp

end ProSto.Gaussian
