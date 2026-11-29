import ProSto.Brownian.IncrementVectorGaussian
import ProSto.Brownian.DisjointIncrementCovarianceAlgebra
import ProSto.Brownian.IncrementVarianceMinAlgebra
import ProSto.Gaussian.DiagonalCharacteristicIndependence

/-!
# Independence of Brownian increments from the covariance calculation

Source: the reverse implication of `bmcov`, `ch-brownien.tex`, lines 303–311.
For a finite ordered time grid, this module transfers joint Gaussianity to
the increment vector, computes its covariance entries by the four `min`
terms in the text, and applies the diagonal-covariance Gaussian independence
theorem. The process-wide stationarity and final Brownian characterization
are not assembled here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Brownian

/-- On a finite ordered time grid, a centered jointly Gaussian value vector
with covariance kernel `min` has independent successive increments. The
second-moment hypothesis is the source's displayed identity
`E[X_s X_t] = min(s,t)`; centeredness converts it to the covariance kernel.
-/
theorem independent_increments_of_gaussian_min_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (time : Fin (n + 1) → ℝ) (B : ℝ → Ω → ℝ)
    (hOrdered : StrictMono time) (hInitial : time 0 = 0)
    (hValues : HasGaussianLaw (fun ω k => B (time k) ω) P)
    (hCentered : ∀ k, ∫ ω, B (time k) ω ∂P = 0)
    (hSecondMoment : ∀ k l,
      ∫ ω, B (time k) ω * B (time l) ω ∂P = min (time k) (time l)) :
    iIndepFun (fun (i : Fin n) ω =>
      B (time i.succ) ω - B (time i.castSucc) ω) P := by
  letI : IsProbabilityMeasure P := hValues.isProbabilityMeasure
  let dB : Fin n → Ω → ℝ := fun i ω =>
    B (time i.succ) ω - B (time i.castSucc) ω
  have hIncGaussian : HasGaussianLaw (fun ω i => dB i ω) P := by
    simpa [dB] using
      incrementVector_hasGaussianLaw_of_valueVector hn time B hOrdered hInitial hValues
  have hCovValues (i j : Fin (n + 1)) :
      ProbabilityTheory.covariance (fun ω => B (time i) ω)
        (fun ω => B (time j) ω) P = min (time i) (time j) := by
    rw [ProbabilityTheory.covariance_eq_sub
      (hValues.eval i).memLp_two (hValues.eval j).memLp_two]
    change (∫ ω, B (time i) ω * B (time j) ω ∂P) -
        (∫ ω, B (time i) ω ∂P) * ∫ ω, B (time j) ω ∂P = _
    rw [hSecondMoment i j, hCentered i, hCentered j]
    simp
  have hIncFormula (i j : Fin n) :
      ProbabilityTheory.covariance (dB i) (dB j) P =
        min (time i.succ) (time j.succ) -
          min (time i.succ) (time j.castSucc) -
          min (time i.castSucc) (time j.succ) +
          min (time i.castSucc) (time j.castSucc) := by
    rw [ProbabilityTheory.covariance_fun_sub_fun_sub
      (hValues.eval i.succ).memLp_two (hValues.eval i.castSucc).memLp_two
      (hValues.eval j.succ).memLp_two (hValues.eval j.castSucc).memLp_two]
    rw [hCovValues, hCovValues, hCovValues, hCovValues]
  have hTimeMono : Monotone time := hOrdered.monotone
  have hTimeNonneg (i : Fin (n + 1)) : 0 ≤ time i := by
    rw [← hInitial]
    exact hTimeMono (Fin.zero_le i)
  have hDiagonal (i : Fin n) :
      ProbabilityTheory.covariance (dB i) (dB i) P =
        time i.succ - time i.castSucc := by
    rw [hIncFormula]
    have hmin := increment_variance_min_eq_sub (hTimeNonneg i.castSucc)
      (hTimeMono i.castSucc_le_succ)
    nlinarith
  have hOffLow (i j : Fin n) (hij : i < j) :
      ProbabilityTheory.covariance (dB i) (dB j) P = 0 := by
    have hleft := hTimeMono (Fin.castSucc_le_succ i)
    have hmiddle := hTimeMono (Fin.succ_le_castSucc_iff.mpr hij)
    have hright := hTimeMono (Fin.castSucc_le_succ j)
    rw [hIncFormula]
    have hzero := disjoint_increment_covariance_min_eq_zero hleft hmiddle hright
    nlinarith
  have hOffDiagonal (i j : Fin n) (hij : i ≠ j) :
      ProbabilityTheory.covariance (dB i) (dB j) P = 0 := by
    by_cases hlt : i < j
    · exact hOffLow i j hlt
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      rw [ProbabilityTheory.covariance_comm]
      exact hOffLow j i hji
  have hDualDiagonal :
      ∀ i j : Fin n, i ≠ j →
        ∀ (L₁ : StrongDual ℝ ℝ) (L₂ : StrongDual ℝ ℝ),
        ProbabilityTheory.covariance (fun ω => L₁ (dB i ω))
          (fun ω => L₂ (dB j ω)) P = 0 := by
    intro i j hij L₁ L₂
    have hL (L : StrongDual ℝ ℝ) (x : ℝ) : L x = x * L 1 := by
      calc
        L x = L (x • (1 : ℝ)) := by simp
        _ = x • L 1 := map_smul L x 1
        _ = x * L 1 := by rw [smul_eq_mul]
    have hfun₁ : (fun ω => L₁ (dB i ω)) = fun ω => dB i ω * L₁ 1 := by
      funext ω
      exact hL L₁ (dB i ω)
    have hfun₂ : (fun ω => L₂ (dB j ω)) = fun ω => dB j ω * L₂ 1 := by
      funext ω
      exact hL L₂ (dB j ω)
    rw [hfun₁, hfun₂, ProbabilityTheory.covariance_mul_const_left,
      ProbabilityTheory.covariance_mul_const_right, hOffDiagonal i j hij]
    simp
  exact ProSto.Gaussian.jointGaussian_iIndep_of_diagonalCovariance
    hIncGaussian hDualDiagonal

end ProSto.Brownian
