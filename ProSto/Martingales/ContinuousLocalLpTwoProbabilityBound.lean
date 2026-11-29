import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! A generic actual L2-class Markov estimate, used to derive a common
almost-sure compact subsequence from the already constructed L2 limits.
Neither a source law nor a desired probability bound is assumed. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_Lp_two_probability_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) (f : Lp E 2 P)
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hbound : ‖f‖ ≤ s) :
    P {ω | ENNReal.ofReal r ≤ ‖(f : Ω → E) ω‖ₑ} ≤ ENNReal.ofReal ((s/r)^2) := by
  have hm := meas_ge_le_mul_pow_eLpNorm_enorm P (p := 2) (by norm_num) (by norm_num)
    (f := (f : Ω → E)) (ε := ENNReal.ofReal r)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) (by intro h;exact False.elim (ENNReal.ofReal_ne_top h))
  have hf : eLpNorm (f : Ω → E) 2 P ≤ ENNReal.ofReal s := by
    rw [← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hbound
  calc
    _ ≤ (ENNReal.ofReal r)⁻¹^(2 : ℝ)*eLpNorm (f : Ω → E) 2 P^(2 : ℝ) := hm
    _ ≤ (ENNReal.ofReal r)⁻¹^(2 : ℝ)*(ENNReal.ofReal s)^(2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((s/r)^2) := by
      rw [ENNReal.rpow_two,ENNReal.rpow_two,ENNReal.ofReal_pow (div_nonneg hs hr.le) 2,
        ENNReal.ofReal_div_of_pos hr,div_eq_mul_inv,mul_pow]
      ring

end
end ProSto.Martingales
