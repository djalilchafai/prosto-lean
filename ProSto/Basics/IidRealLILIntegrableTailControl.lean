import Mathlib.Probability.StrongLaw

/-! Integrable identical marginals give `Z_n/n→0` AE by the tail-sum bound
and Borel--Cantelli. Independence is not required. This is applied to the
actual excursion squares, whose finite first moment was derived by Doob.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_identDistrib_nonnegative_div_nat_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hi : Integrable (Z 0) P) (hid : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (hn : ∀ n ω, 0 ≤ Z n ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω / (n : ℝ)) atTop (𝓝 0) := by
  let : MeasureSpace Ω := { toMeasurableSpace := mΩ, volume := P }
  have hBC (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω * ((k : ℝ)+1) ≤ n := by
    have hsum : (∑' n : ℕ, P {ω | (n : ℝ) < Z n ω * ((k : ℝ)+1)}) < ∞ := by
      have he : (fun n : ℕ => P {ω | (n : ℝ) < Z n ω * ((k : ℝ)+1)}) =
          fun n : ℕ => P {ω | (n : ℝ) < Z 0 ω * ((k : ℝ)+1)} := by
        funext n
        exact ((hid n).comp (show Measurable (fun x : ℝ => x * ((k : ℝ)+1)) by fun_prop)).measure_mem_eq (measurableSet_Ioi (a := (n : ℝ)))
      rw [he]
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      exact tsum_prob_mem_Ioi_lt_top (X := fun ω => Z 0 ω * ((k : ℝ)+1)) (hi.mul_const _)
        (fun ω => (mul_nonneg (hn 0 ω) hk : 0 ≤ Z 0 ω * ((k : ℝ)+1)))
    filter_upwards [ae_eventually_notMem hsum.ne] with ω hω
    filter_upwards [hω] with n hnot
    change ¬ (n : ℝ) < Z n ω * ((k : ℝ)+1) at hnot
    exact le_of_not_gt hnot
  filter_upwards [ae_all_iff.mpr hBC] with ω hω
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (hn n ω) (Nat.cast_nonneg n))
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / b)
    have hkp : 0 < (k : ℝ)+1 := by positivity
    have hk' : 1 < (k : ℝ)*b := (div_lt_iff₀ hb).mp hk
    have hsmall : 1 / ((k : ℝ)+1) < b := (div_lt_iff₀ hkp).mpr (by nlinarith)
    filter_upwards [hω k, eventually_ge_atTop 1] with n hbound hnpos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hle : Z n ω / (n : ℝ) ≤ 1 / ((k : ℝ)+1) := by
      apply (div_le_iff₀ hn0).mpr
      have hh : Z n ω ≤ (n : ℝ) / ((k : ℝ)+1) := (le_div_iff₀ hkp).mpr hbound
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hh
    exact hle.trans_lt hsmall

end ProSto.Basics
