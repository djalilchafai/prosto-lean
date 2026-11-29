import ProSto.Brownian.IncrementCovarianceIndependence

/-!
# Stationarity of Brownian increments on a finite time grid

Source: the reverse implication of `bmcov`, `ch-brownien.tex`, lines 308–311.
The source computes the increment covariance matrix as diagonal with entries
`tᵢ₊₁ - tᵢ`. A scalar marginal of the jointly Gaussian increment vector is
therefore centered Gaussian with that variance, so its law is determined by
the interval length.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Brownian

/-- Each successive increment on a strictly increasing grid starting at zero
has centered Gaussian law, with variance equal to the length of its interval.
This is the stationarity conclusion drawn in the course from the increment
covariance matrix.
-/
theorem increment_has_gaussian_law_of_min_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (time : Fin (n + 1) → ℝ) (B : ℝ → Ω → ℝ)
    (hOrdered : StrictMono time) (hInitial : time 0 = 0)
    (hValues : HasGaussianLaw (fun ω k => B (time k) ω) P)
    (hCentered : ∀ k, ∫ ω, B (time k) ω ∂P = 0)
    (hSecondMoment : ∀ k l,
      ∫ ω, B (time k) ω * B (time l) ω ∂P = min (time k) (time l))
    (i : Fin n) :
    HasLaw (fun ω => B (time i.succ) ω - B (time i.castSucc) ω)
      (gaussianReal 0 (time i.succ - time i.castSucc).toNNReal) P := by
  letI : IsProbabilityMeasure P := hValues.isProbabilityMeasure
  let dB : Fin n → Ω → ℝ := fun j ω =>
    B (time j.succ) ω - B (time j.castSucc) ω
  have hIncGaussian : HasGaussianLaw (fun ω j => dB j ω) P := by
    simpa [dB] using
      incrementVector_hasGaussianLaw_of_valueVector hn time B hOrdered hInitial hValues
  have hScalar := hIncGaussian.eval i
  have hMean : ∫ ω, dB i ω ∂P = 0 := by
    simp only [dB]
    rw [integral_sub ((hValues.eval i.succ).memLp_two.integrable (by norm_num))
      ((hValues.eval i.castSucc).memLp_two.integrable (by norm_num))]
    rw [hCentered i.succ, hCentered i.castSucc]
    ring
  have hCovariance : covariance (dB i) (dB i) P =
      time i.succ - time i.castSucc := by
    have hsecond (j k : Fin (n + 1)) : covariance
        (fun ω => B (time j) ω) (fun ω => B (time k) ω) P =
          min (time j) (time k) := by
      rw [covariance_eq_sub (hValues.eval j).memLp_two (hValues.eval k).memLp_two]
      simp [hCentered, hSecondMoment]
    change covariance
      (fun ω => B (time i.succ) ω - B (time i.castSucc) ω)
      (fun ω => B (time i.succ) ω - B (time i.castSucc) ω) P = _
    rw [covariance_fun_sub_fun_sub
      (hValues.eval i.succ).memLp_two (hValues.eval i.castSucc).memLp_two
      (hValues.eval i.succ).memLp_two (hValues.eval i.castSucc).memLp_two]
    rw [hsecond, hsecond, hsecond, hsecond]
    have hmono : Monotone time := hOrdered.monotone
    have hnonneg : 0 ≤ time i.castSucc := by
      rw [← hInitial]
      exact hmono (Fin.zero_le i.castSucc)
    have hmin := increment_variance_min_eq_sub hnonneg
      (hmono (Fin.castSucc_le_succ i))
    nlinarith
  have hvariance : Var[dB i; P] = time i.succ - time i.castSucc := by
    rw [← covariance_self hScalar.aemeasurable]
    exact hCovariance
  have hLaw := hScalar.map_eq_gaussianReal
  rw [hMean, hvariance] at hLaw
  exact ⟨hScalar.aemeasurable, hLaw⟩

/-- The source's increment conclusion on a finite grid: the increments are
independent, and each marginal law is determined by its interval length.
The first component reuses the audited diagonal covariance independence
calculation; the second is the stationarity calculation above.
-/
theorem independent_stationary_increments_of_min_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (time : Fin (n + 1) → ℝ) (B : ℝ → Ω → ℝ)
    (hOrdered : StrictMono time) (hInitial : time 0 = 0)
    (hValues : HasGaussianLaw (fun ω k => B (time k) ω) P)
    (hCentered : ∀ k, ∫ ω, B (time k) ω ∂P = 0)
    (hSecondMoment : ∀ k l,
      ∫ ω, B (time k) ω * B (time l) ω ∂P = min (time k) (time l)) :
    iIndepFun (fun (i : Fin n) ω =>
      B (time i.succ) ω - B (time i.castSucc) ω) P ∧
    ∀ i : Fin n,
      HasLaw (fun ω => B (time i.succ) ω - B (time i.castSucc) ω)
        (gaussianReal 0 (time i.succ - time i.castSucc).toNNReal) P := by
  exact ⟨independent_increments_of_gaussian_min_covariance
      hn time B hOrdered hInitial hValues hCentered hSecondMoment,
    fun i => increment_has_gaussian_law_of_min_covariance
      hn time B hOrdered hInitial hValues hCentered hSecondMoment i⟩

end ProSto.Brownian
