import ProSto.Conditioning.SourceConditionalCauchySchwarz
import Mathlib.Analysis.Real.Sqrt

/-! Absolute-product, square-root and zero-moment forms of actual source
conditional Cauchy–Schwarz. No division by a conditional moment and no
regular conditional law are used, so degenerate conditioning cells remain. -/
open MeasureTheory Filter
namespace ProSto.Conditioning

lemma sourceCauchySchwarz_sqrt_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ a*b) : |c| ≤ Real.sqrt a*Real.sqrt b := by
  have hn : 0 ≤ Real.sqrt a*Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (Real.sqrt a*Real.sqrt b)^2=a*b := by
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  nlinarith [sq_abs c,abs_nonneg c]

 theorem sourceSignedCandidate_cauchySchwarz_abs_product
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (fun ω => (sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|)
      (hX.integrable_mul hY).abs ω)^2) ≤ᵐ[μ]
      fun ω => sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω *
        sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω := by
  letI : MeasurableSpace Ω := mΩ
  have hXa : MemLp (fun ω => |X ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hX.norm
  have hYa : MemLp (fun ω => |Y ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hY.norm
  have hp := sourceSignedCandidate_congr_ae μ B hB (fun ω => |X ω| * |Y ω|)
    (fun ω => |X ω*Y ω|) (hXa.integrable_mul hYa) (hX.integrable_mul hY).abs
    (Eventually.of_forall fun ω => (abs_mul (X ω) (Y ω)).symm)
  have hx := sourceSignedCandidate_congr_ae μ B hB (fun ω => |X ω|^2)
    (fun ω => (X ω)^2) hXa.integrable_sq hX.integrable_sq (Eventually.of_forall fun ω => sq_abs (X ω))
  have hy := sourceSignedCandidate_congr_ae μ B hB (fun ω => |Y ω|^2)
    (fun ω => (Y ω)^2) hYa.integrable_sq hY.integrable_sq (Eventually.of_forall fun ω => sq_abs (Y ω))
  filter_upwards [sourceSignedCandidate_cauchySchwarz μ B hB _ _ hXa hYa,hp,hx,hy]
    with ω hh hp hx hy
  rwa [hp,hx,hy] at hh

 theorem sourceSignedCandidate_cauchySchwarz_sqrt
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (fun ω => |sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω)
      (hX.integrable_mul hY) ω|) ≤ᵐ[μ]
      fun ω => Real.sqrt (sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω) *
        Real.sqrt (sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω) := by
  letI : MeasurableSpace Ω := mΩ
  filter_upwards [sourceSignedCandidate_cauchySchwarz μ B hB X Y hX hY,
    sourceSignedCandidate_nonneg μ B hB (fun ω => (X ω)^2) hX.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _),
    sourceSignedCandidate_nonneg μ B hB (fun ω => (Y ω)^2) hY.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)] with ω hh hx hy
  exact sourceCauchySchwarz_sqrt_bound _ _ _ hx hy hh

 theorem sourceSignedCandidate_cauchySchwarz_abs_sqrt
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|) (hX.integrable_mul hY).abs ≤ᵐ[μ]
      fun ω => Real.sqrt (sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω) *
        Real.sqrt (sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω) := by
  letI : MeasurableSpace Ω := mΩ
  filter_upwards [sourceSignedCandidate_cauchySchwarz_abs_product μ B hB X Y hX hY,
    sourceSignedCandidate_nonneg μ B hB (fun ω => (X ω)^2) hX.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _),
    sourceSignedCandidate_nonneg μ B hB (fun ω => (Y ω)^2) hY.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)] with ω hh hx hy
  exact (le_abs_self _).trans (sourceCauchySchwarz_sqrt_bound _ _ _ hx hy hh)

 theorem sourceSignedCandidate_cauchySchwarz_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∀ᵐ ω ∂μ, (sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω=0 ∨
      sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω=0) →
      sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω) (hX.integrable_mul hY) ω=0 ∧
      sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|) (hX.integrable_mul hY).abs ω=0 := by
  letI : MeasurableSpace Ω := mΩ
  filter_upwards [sourceSignedCandidate_cauchySchwarz μ B hB X Y hX hY,
    sourceSignedCandidate_cauchySchwarz_abs_product μ B hB X Y hX hY] with ω hh ha
  intro hz
  rcases hz with hz|hz
  · rw [hz,zero_mul] at hh ha
    constructor <;> nlinarith [sq_nonneg (sourceSignedConditionalCandidate μ B hB
      (fun ω => X ω*Y ω) (hX.integrable_mul hY) ω),sq_nonneg (sourceSignedConditionalCandidate μ B hB
      (fun ω => |X ω*Y ω|) (hX.integrable_mul hY).abs ω)]
  · rw [hz,mul_zero] at hh ha
    constructor <;> nlinarith [sq_nonneg (sourceSignedConditionalCandidate μ B hB
      (fun ω => X ω*Y ω) (hX.integrable_mul hY) ω),sq_nonneg (sourceSignedConditionalCandidate μ B hB
      (fun ω => |X ω*Y ω|) (hX.integrable_mul hY).abs ω)]

end ProSto.Conditioning
