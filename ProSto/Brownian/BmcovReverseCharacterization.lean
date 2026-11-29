import ProSto.Brownian.IncrementStationarity
import ProSto.Gaussian.AffineStability
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Reverse characterization in `bmcov`

Source: `ch-brownien.tex`, Theorem `bmcov`, reverse implication,
lines 303–315. The finite-grid proof computes the covariance of successive
increments from the four `min` terms, then uses diagonal covariance to obtain
independence and the diagonal entries to obtain their stationary Gaussian laws.
The resulting independent increments and one-time laws are assembled into
Brownian finite-dimensional laws by Mathlib. Almost-sure continuity is an
explicit hypothesis, as in the course statement.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

private def valueVectorMap {n : ℕ} (time : Fin (n + 1) → ℝ≥0)
    (I : Finset ℝ≥0) (hTime : ∀ i, time i ∈ I) :
    (I → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ)
      (ι := I) (φ := fun _ => ℝ)
      ⟨time i, hTime i⟩

private theorem valueVector_hasGaussianLaw_of_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (time : Fin (n + 1) → ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (hGaussian : IsGaussianProcess B P) :
    HasGaussianLaw (fun ω i => B (time i) ω) P := by
  let I : Finset ℝ≥0 := Finset.univ.image time
  have hTime (i : Fin (n + 1)) : time i ∈ I := by
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hMapped : HasGaussianLaw
      (fun ω => valueVectorMap time I hTime (I.restrict (B · ω))) P :=
    (hGaussian.hasGaussianLaw I).map (valueVectorMap time I hTime)
  apply hMapped.congr
  filter_upwards with ω
  funext i
  simp [I, valueVectorMap]

private theorem independent_increments_on_monotone_grid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (hMonotone : Monotone time)
    (hGaussian : IsGaussianProcess B P)
    (hCentered : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hSecondMoment : ∀ s t,
      ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ)) :
    iIndepFun (fun (i : Fin n) ω =>
      B (time i.succ) ω - B (time i.castSucc) ω) P := by
  letI : IsProbabilityMeasure P := hGaussian.isProbabilityMeasure
  let dB : Fin n → Ω → ℝ := fun i ω =>
    B (time i.succ) ω - B (time i.castSucc) ω
  have hValues := valueVector_hasGaussianLaw_of_process time B hGaussian
  have hIncGaussian : HasGaussianLaw (fun ω i => dB i ω) P := by
    have hImage : HasGaussianLaw
        (fun ω => differenceMap (fun k => B (time k) ω)) P := by
      simpa using ProSto.Gaussian.affine_image_hasGaussianLaw
        hValues differenceMap (0 : Fin n → ℝ)
    apply hImage.congr
    filter_upwards with ω
    funext i
    simp [dB, differenceMap]
  have hCovValues (i j : Fin (n + 1)) :
      covariance (fun ω => B (time i) ω) (fun ω => B (time j) ω) P =
        min (time i : ℝ) (time j : ℝ) := by
    rw [covariance_eq_sub (hValues.eval i).memLp_two (hValues.eval j).memLp_two]
    simp [hCentered, hSecondMoment]
  have hIncFormula (i j : Fin n) :
      covariance (dB i) (dB j) P =
        min (time i.succ : ℝ) (time j.succ : ℝ) -
          min (time i.succ : ℝ) (time j.castSucc : ℝ) -
          min (time i.castSucc : ℝ) (time j.succ : ℝ) +
          min (time i.castSucc : ℝ) (time j.castSucc : ℝ) := by
    rw [covariance_fun_sub_fun_sub
      (hValues.eval i.succ).memLp_two (hValues.eval i.castSucc).memLp_two
      (hValues.eval j.succ).memLp_two (hValues.eval j.castSucc).memLp_two]
    rw [hCovValues, hCovValues, hCovValues, hCovValues]
  have hTimeMono : Monotone (fun i => (time i : ℝ)) :=
    fun i j hij => by exact_mod_cast hMonotone hij
  have hDiagonal (i : Fin n) :
      covariance (dB i) (dB i) P = (time i.succ : ℝ) - time i.castSucc := by
    rw [hIncFormula]
    have hmin := increment_variance_min_eq_sub (by positivity : (0 : ℝ) ≤ time i.castSucc)
      (hTimeMono (Fin.castSucc_le_succ i))
    nlinarith
  have hOffLow (i j : Fin n) (hij : i < j) :
      covariance (dB i) (dB j) P = 0 := by
    rw [hIncFormula]
    have hleft := hTimeMono (Fin.castSucc_le_succ i)
    have hmiddle := hTimeMono (Fin.succ_le_castSucc_iff.mpr hij)
    have hright := hTimeMono (Fin.castSucc_le_succ j)
    have hzero := disjoint_increment_covariance_min_eq_zero hleft hmiddle hright
    nlinarith
  have hOffDiagonal (i j : Fin n) (hij : i ≠ j) :
      covariance (dB i) (dB j) P = 0 := by
    by_cases hlt : i < j
    · exact hOffLow i j hlt
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      rw [covariance_comm]
      exact hOffLow j i hji
  have hDualDiagonal :
      ∀ i j : Fin n, i ≠ j →
        ∀ (L₁ : StrongDual ℝ ℝ) (L₂ : StrongDual ℝ ℝ),
        covariance (fun ω => L₁ (dB i ω)) (fun ω => L₂ (dB j ω)) P = 0 := by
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
    rw [hfun₁, hfun₂, covariance_mul_const_left,
      covariance_mul_const_right, hOffDiagonal i j hij]
    simp
  exact ProSto.Gaussian.jointGaussian_iIndep_of_diagonalCovariance
    hIncGaussian hDualDiagonal

/-- Gaussianity plus the source's four-term covariance calculation gives
independent successive increments on every finite nondecreasing time grid.
The same diagonal entries yield the stationary centered Gaussian law of each
increment.
-/
theorem hasIndependentStationaryIncrements_of_gaussian_min_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ)
    (hGaussian : IsGaussianProcess B P)
    (hCentered : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hSecondMoment : ∀ s t,
      ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ)) :
    HasIndepIncrements B P ∧
    ∀ t, HasLaw (B t) (gaussianReal 0 t) P := by
  letI : IsProbabilityMeasure P := hGaussian.isProbabilityMeasure
  have hIncrements : HasIndepIncrements B P := by
    intro n time hMonotone
    exact independent_increments_on_monotone_grid time B hMonotone
      hGaussian hCentered hSecondMoment
  have hMarginal (t : ℝ≥0) : HasLaw (B t) (gaussianReal 0 t) P := by
    let hScalar := hGaussian.hasGaussianLaw_eval t
    have hMean : ∫ ω, B t ω ∂P = 0 := hCentered t
    have hVariance : Var[B t; P] = t := by
      rw [← covariance_self hScalar.aemeasurable]
      rw [covariance_eq_sub hScalar.memLp_two hScalar.memLp_two]
      change (∫ ω, B t ω * B t ω ∂P) -
        (∫ ω, B t ω ∂P) * ∫ ω, B t ω ∂P = (t : ℝ)
      rw [hSecondMoment t t, hMean]
      simp
    have hLaw := hScalar.map_eq_gaussianReal
    rw [hMean, hVariance] at hLaw
    exact ⟨hScalar.aemeasurable, by simpa using hLaw⟩
  exact ⟨hIncrements, hMarginal⟩

/-- The reverse implication in `bmcov`. Finite-grid increments are handled
explicitly before Mathlib assembles the finite-dimensional laws from their
independence and Gaussian marginal laws. The assumed path continuity then
gives `IsBrownianReal`.
-/
theorem isBrownianReal_of_gaussian_centered_min_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ)
    (hGaussian : IsGaussianProcess B P)
    (hCentered : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hSecondMoment : ∀ s t,
      ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ))
    (hContinuous : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    IsBrownianReal B P := by
  obtain ⟨hIncrements, hMarginal⟩ :=
    hasIndependentStationaryIncrements_of_gaussian_min_second_moment
      B hGaussian hCentered hSecondMoment
  have hPreBrownian : IsPreBrownianReal B P :=
    HasIndepIncrements.isPreBrownianReal_of_hasLaw hMarginal hIncrements
  exact { toIsPreBrownianReal := hPreBrownian, cont := hContinuous }

end ProSto.Brownian
