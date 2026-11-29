import ProSto.Basics.StableLevyDyadicBandProductModel
import Mathlib.Probability.BorelCantelli

/-! The actual product small bands obey summable uniform path bounds,
by their derived compact maximum estimate and Borel--Cantelli. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyDyadicBandEnvelope (α : ℝ) (j : ℕ) : ℝ := (stableLevyDyadicRadius j)^((2-α)/4)

theorem stableLevyDyadicBandEnvelope_pos (α : ℝ) (j : ℕ) : 0 < stableLevyDyadicBandEnvelope α j :=
  Real.rpow_pos_of_pos (stableLevyDyadicRadius_pos j) _

theorem stableLevyDyadicBandEnvelope_summable (α : ℝ) (hα2 : α < 2) : Summable (stableLevyDyadicBandEnvelope α) :=
  stableLevyDyadicRadius_rpow_summable _ (by linarith)

theorem stableLevyDyadicBandEnvelope_sq (α : ℝ) (j : ℕ) :
    (stableLevyDyadicBandEnvelope α j)^2 = (stableLevyDyadicRadius j)^((2-α)/2) := by
  rw [stableLevyDyadicBandEnvelope,← Real.rpow_natCast,← Real.rpow_mul (stableLevyDyadicRadius_pos j).le]
  congr 1
  norm_num
  ring

theorem stableLevyDyadicBandProcess_eventually_uniform_bound (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    ∀ᵐ z : StableLevyBandSeriesSample ∂stableLevyBandSeriesInput α p,
      ∃ N,∀ j ≥ N,∀ t : ℝ≥0,t ≤ T → |stableLevyDyadicBandProcess α p j z t| ≤ stableLevyDyadicBandEnvelope α j := by
  let F : ℕ → StableLevyBandSeriesSample → ℝ≥0∞ := fun j z =>
    stableLevyCenteredCompoundCompactMaximum (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) T (z j)
  let bad : ℕ → Set StableLevyBandSeriesSample := fun j => {z | ENNReal.ofReal ((stableLevyDyadicBandEnvelope α j)^2) ≤ F j z}
  let C : ℝ := 4*(T : ℝ)*(α/(2-α))
  have hbound (j : ℕ) : stableLevyBandSeriesInput α p (bad j) ≤
      ENNReal.ofReal (C*(stableLevyDyadicRadius j)^((2-α)/2)) := by
    have hm : Measurable (F j) := (stableLevyCenteredCompoundCompactMaximum_measurable _ _ T).comp (measurable_pi_apply j)
    have hδ : 0 < stableLevyDyadicBandEnvelope α j := stableLevyDyadicBandEnvelope_pos α j
    have hh := meas_ge_le_lintegral_div (μ := stableLevyBandSeriesInput α p) hm.aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ))) ENNReal.ofReal_ne_top
    have he := stableLevyDyadicBandProcess_maximum_energy α p hα hα2 hp0 hp1 j T
    have hratio : (4*(T : ℝ)*((α/(2-α))*(stableLevyDyadicRadius j)^(2-α)))/(stableLevyDyadicBandEnvelope α j)^2 =
        C*(stableLevyDyadicRadius j)^((2-α)/2) := by
      rw [stableLevyDyadicBandEnvelope_sq]
      calc
        _ = C*((stableLevyDyadicRadius j)^(2-α)/(stableLevyDyadicRadius j)^((2-α)/2)) := by dsimp only [C];ring
        _ = C*(stableLevyDyadicRadius j)^((2-α)-((2-α)/2)) := congrArg (fun x : ℝ => C*x) (Real.rpow_sub (stableLevyDyadicRadius_pos j) (2-α) ((2-α)/2)).symm
        _ = _ := by congr 2;ring
    apply hh.trans
    rw [← hratio,ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]
    exact mul_le_mul_of_nonneg_right he bot_le
  have hs : Summable (fun j => C*(stableLevyDyadicRadius j)^((2-α)/2)) :=
    (stableLevyDyadicRadius_rpow_summable _ (by linarith)).mul_left C
  have ht : ∑' j,stableLevyBandSeriesInput α p (bad j) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum hbound).trans_lt hs.tsum_ofReal_lt_top)
  filter_upwards [ae_finite_setOfPred_mem ht] with z hz
  obtain ⟨N,hN⟩ := hz.bddAbove
  refine ⟨N+1,fun j hj t ht => ?_⟩
  have hnot : z ∉ bad j := by intro hh;have := hN hh;omega
  have hmax : F j z < ENNReal.ofReal ((stableLevyDyadicBandEnvelope α j)^2) := lt_of_not_ge hnot
  have hc : ENNReal.ofReal ((stableLevyDyadicBandProcess α p j z t)^2) ≤ F j z :=
    le_iSup (fun s : Iic T => ENNReal.ofReal ((stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p j)
      (stableLevyDyadicBandRate α p j) (z j) s.val)^2)) ⟨t,ht⟩
  have hδ := stableLevyDyadicBandEnvelope_pos α j
  have hsq := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).mp (hc.trans_lt hmax)
  nlinarith [sq_abs (stableLevyDyadicBandProcess α p j z t),abs_nonneg (stableLevyDyadicBandProcess α p j z t)]

end ProSto.Basics
