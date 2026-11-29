import ProSto.Brownian.DonskerScalarClt
import ProSto.Brownian.DonskerFloorClock
import ProSto.Martingales.MartingaleCltInitialValueReduction

/-! The actual interpolation term vanishes in L² at each observation time.
Only the original second moment and equality of increment laws are used;
there is no maximum-increment, higher-moment or remainder hypothesis. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_moving_scaled_L2_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (j : ℕ → ℕ) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => c n * X (j n) ω) 2 P) atTop (𝓝 0) := by
  have hn : Tendsto (fun n => ‖c n‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, ENNReal.ofReal_zero, ofReal_norm] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc.norm
  have hh := ENNReal.Tendsto.mul_const hn (Or.inr hL2.eLpNorm_ne_top)
  simp only [zero_mul] at hh
  apply hh.congr'
  exact Eventually.of_forall fun n => by
    change ‖c n‖ₑ * eLpNorm (X 0) 2 P = eLpNorm ((c n) • X (j n)) 2 P
    rw [eLpNorm_const_smul, (heq (j n)).eLpNorm_eq]

theorem donsker_scale_tendsto (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)*v)) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  simpa only [mul_comm] using
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop hv

theorem donsker_interpolation_remainder_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (v : ℝ) (hv : 0 < v) (t : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun ω => donskerWalk X v n t ω -
      (∑ k ∈ Finset.range (donskerFloorClock n t), X k ω) / Real.sqrt ((n : ℝ)*v)) 2 P)
      atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun n => (n : ℝ)*(t : ℝ) - donskerFloorClock n t
  have hα0 (n : ℕ) : 0 ≤ α n := sub_nonneg.mpr
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2))
  have hα1 (n : ℕ) : α n ≤ 1 := by
    have hh := (Nat.lt_floor_add_one ((n : ℝ)*(t : ℝ))).le
    dsimp only [α, donskerFloorClock]
    linarith
  have hc : Tendsto (fun n : ℕ => α n / Real.sqrt ((n : ℝ)*v)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (hα0 n) (Real.sqrt_nonneg _))
      (fun n => div_le_div_of_nonneg_right (hα1 n) (Real.sqrt_nonneg _))
      (tendsto_const_nhds.div_atTop (donsker_scale_tendsto v hv))
  have hh := donsker_moving_scaled_L2_zero P X heq hL2 (fun n => donskerFloorClock n t)
    (fun n => α n / Real.sqrt ((n : ℝ)*v)) hc
  apply hh.congr'
  exact Eventually.of_forall fun n => by
    change eLpNorm (fun ω => α n / Real.sqrt ((n : ℝ)*v) * X (donskerFloorClock n t) ω) 2 P =
      eLpNorm (fun ω => donskerWalk X v n t ω -
        (∑ k ∈ Finset.range (donskerFloorClock n t), X k ω) / Real.sqrt ((n : ℝ)*v)) 2 P
    congr 1
    funext ω
    simp only [donskerWalk, donskerPolygonal, NNReal.coe_mul, NNReal.coe_natCast,
      donskerFloorClock, α, add_div]
    ring

end ProSto.Brownian
