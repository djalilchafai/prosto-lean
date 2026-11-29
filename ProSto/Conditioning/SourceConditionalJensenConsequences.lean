import ProSto.Conditioning.SourceConditionalJensen
import Mathlib.Analysis.Convex.Mul

/-! The two printed consequences of conditional Jensen, ch-conditionnement.tex
485–487: absolute value on L1, and square when the square is integrable
(in particular on L2). No general Holder/Cauchy–Schwarz claim is made. -/
open MeasureTheory Filter
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_jensen_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    (fun ω => |sourceSignedConditionalCandidate μ B hB X hX ω|) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => |X ω|) hX.abs := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simpa only [smul_eq_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  exact sourceSignedCandidate_jensen μ B hB X (fun x => |x|) hc hX hX.abs

 theorem sourceSignedCandidate_jensen_square
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ)
    (hXsq : Integrable (fun ω => (X ω)^2) μ) :
    (fun ω => (sourceSignedConditionalCandidate μ B hB X hX ω)^2) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hXsq := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) :=
    (show Even (2 : ℕ) from ⟨1,by norm_num⟩).convexOn_pow
  exact sourceSignedCandidate_jensen μ B hB X (fun x => x^2) hc hX hXsq

 theorem sourceSignedCandidate_jensen_square_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    (fun ω => (sourceSignedConditionalCandidate μ B hB X (hX.integrable (by norm_num)) ω)^2) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq :=
  sourceSignedCandidate_jensen_square μ B hB X (hX.integrable (by norm_num)) hX.integrable_sq

end ProSto.Conditioning
