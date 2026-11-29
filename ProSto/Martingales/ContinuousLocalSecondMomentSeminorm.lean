import ProSto.Martingales.ContinuousLocalUniformSquareIntegrability
import Mathlib.MeasureTheory.Function.L2Space

/-! Derived conversion of real second-moment bounds to actual L2 seminorm
bounds. This is a measure-theoretic helper, not a source bracket/SLLN contract. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_eLpNorm_two_of_square_bound {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (hf : MemLp f 2 P) (K : ℝ) (hb : (∫ ω, (f ω)^2 ∂P) ≤ K) :
    eLpNorm f 2 P ≤ ENNReal.ofReal K ^ ((1 : ℝ)/2) := by
  have he : eLpNorm f 2 P ^ (2 : ℝ)=ENNReal.ofReal (∫ ω, (f ω)^2 ∂P) := by
    calc
      _ = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P :=
        eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable
      _ = ∫⁻ ω, ENNReal.ofReal ((f ω)^2) ∂P := by
        apply lintegral_congr_ae
        apply Eventually.of_forall
        intro ω
        change ‖f ω‖ₑ ^ (2 : ℝ)=ENNReal.ofReal ((f ω)^2)
        rw [ENNReal.rpow_two,← ofReal_norm,pow_two,← ENNReal.ofReal_mul (norm_nonneg _)]
        congr 1
        simp only [Real.norm_eq_abs]
        nlinarith [sq_abs (f ω)]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
        (Eventually.of_forall (fun ω => sq_nonneg _))).symm
  have hpow : eLpNorm f 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal K := he.trans_le (ENNReal.ofReal_le_ofReal hb)
  have hh := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_mul] at hh
  norm_num at hh ⊢
  exact hh

end
end ProSto.Martingales
