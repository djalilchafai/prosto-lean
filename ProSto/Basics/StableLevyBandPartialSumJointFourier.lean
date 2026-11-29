import ProSto.Basics.StableLevyBandProcessJointFourier
import ProSto.Basics.StableLevyBandMeasurePartition
import ProSto.Basics.StableLevyFiniteFourierFactorization

/-! Actual joint increment Fourier laws of the finite dyadic-band sums,
derived from the independent product model and annular partition. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyBandRawPartialSum (α p : ℝ) (N : ℕ) (z : StableLevyBandSeriesSample) (t : ℝ≥0) : ℝ :=
  ∑ l : Fin N,stableLevyDyadicBandProcess α p l.val z t

theorem stableLevyBandRawPartialSum_joint_fourier (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ z : StableLevyBandSeriesSample,∏ j : Fin k,Complex.exp ((((stableLevyBandRawPartialSum α p N z (u j.succ)-
      stableLevyBandRawPartialSum α p N z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) ∂stableLevyBandSeriesInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
        stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) (θ j)) := by
  letI (l : ℕ) := stableLevyDyadicBandInput_probability α p hα hp0 hp1 l
  let G : ℕ → StableLevyCompoundPathSample → ℂ := fun l ω => ∏ j : Fin k,Complex.exp ((((stableLevyCenteredCompoundPath
    (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) ω (u j.succ)-
    stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  let H : Fin N → StableLevyBandSeriesSample → ℂ := fun l z => G l.val (z l.val)
  have hG (l : ℕ) : Measurable (G l) := by
    apply Finset.measurable_prod
    intro j hj
    have ha := (stableLevyCenteredCompoundPath_measurable (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) (u j.succ)).sub
      (stableLevyCenteredCompoundPath_measurable (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) (u j.castSucc))
    exact Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp (ha.mul_const (θ j))).mul_const Complex.I)
  have hiNat := iIndepFun_infinitePi (P := stableLevyDyadicBandInput α p) (X := G) hG
  have hi : iIndepFun H (stableLevyBandSeriesInput α p) :=
    iIndepFun.precomp (g := Fin.val (n := N)) Fin.val_injective hiNat
  have hFact := hi.integral_fun_prod_eq_prod_integral (fun l => ((hG l.val).comp (measurable_pi_apply l.val)).aestronglyMeasurable)
  have hpnt (z : StableLevyBandSeriesSample) :
      (∏ j : Fin k,Complex.exp ((((stableLevyBandRawPartialSum α p N z (u j.succ)-
      stableLevyBandRawPartialSum α p N z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)) = ∏ l : Fin N,H l z := by
    dsimp only [stableLevyBandRawPartialSum]
    simp_rw [← Finset.sum_sub_distrib]
    exact stableLevy_finite_fourier_factorization _ θ
  simp_rw [hpnt]
  rw [hFact]
  have hl (l : Fin N) : (∫ z,H l z ∂stableLevyBandSeriesInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
        stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius (l.val+1)) (stableLevyDyadicRadius l.val) (θ j)) :=
    stableLevyDyadicBandProcess_joint_fourier α p hα hp0 hp1 l.val u hu θ
  simp_rw [hl]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Complex.exp_sum,← Finset.mul_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius (l+1)) (stableLevyDyadicRadius l) (θ j)),stableLevyDyadicBandExponent_sum α p (θ j) hα hα2 hp0 hp1 N]

end ProSto.Basics
