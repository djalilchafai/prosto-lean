import ProSto.Gaussian.CochranSampleScalarIndependence
import ProSto.Gaussian.CochranSampleMeanLaw

/-!
# Standardized variables in the sample studentization

Source: `ch-gaussiennes.tex:354–358`. This module records the independent
standard-normal numerator and chi-square denominator used to define the
Student ratio in the course.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Standardized empirical mean. -/
noncomputable def cochranStandardizedMean {n : ℕ} (m σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt n / σ) * (cochranEmpiricalMean n x - m)

/-- Chi-square-scaled empirical variance. -/
noncomputable def cochranScaledSampleVariance {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n - 1 : ℝ) * cochranSampleVariance hn x / σ ^ 2

/-- Student law in the source's defining form: the quotient of an independent
standard normal and the square root of a chi-square variable divided by its
degrees of freedom. -/
noncomputable def cochranStudentLaw (d : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSquareLaw d)).map
    (fun z : ℝ × ℝ => z.1 / Real.sqrt (z.2 / d))

/-- Empirical standard deviation, the square root of the empirical variance. -/
noncomputable def cochranSampleStdDev {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (cochranSampleVariance hn x)

/-- The studentized statistic displayed in the source. -/
noncomputable def cochranStudentStatistic {n : ℕ} (hn : 2 ≤ n) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt n * (cochranEmpiricalMean n x - m) / cochranSampleStdDev hn x

/-- The standardized empirical mean has the standard normal law. -/
theorem cochran_standardizedMean_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (cochranStandardizedMean m σ) = gaussianReal 0 1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let c : ℝ := Real.sqrt n / σ
  have hn0 : 0 < n := by omega
  have hmeanMeas : Measurable (cochranEmpiricalMean n) := by
    unfold cochranEmpiricalMean
    fun_prop
  have hmean := cochran_empiricalMean_law hn m σ hσ
  have hcvar : (c ^ 2) * (σ ^ 2 / n) = 1 := by
    dsimp [c]
    rw [div_pow]
    rw [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]
    field_simp [ne_of_gt hσ, Nat.cast_ne_zero.mpr hn0.ne']
  calc
    _ = (μ.map (cochranEmpiricalMean n)).map (fun y => c * (y - m)) := by
      change μ.map (fun x => c * (cochranEmpiricalMean n x - m)) = _
      rw [Measure.map_map (by fun_prop) hmeanMeas]
      rfl
    _ = (gaussianReal m ((σ ^ 2 / n : ℝ).toNNReal)).map
          (fun y => c * (y - m)) := by rw [hmean]
    _ = ((gaussianReal m ((σ ^ 2 / n : ℝ).toNNReal)).map (fun y => y - m)).map
          (fun z => c * z) := by
      exact (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (gaussianReal 0 ((σ ^ 2 / n : ℝ).toNNReal)).map (fun z => c * z) := by
      rw [gaussianReal_map_sub_const]
      ring_nf
    _ = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext
        change c ^ 2 * ((σ ^ 2 / n : ℝ).toNNReal : ℝ) = 1
        rw [Real.coe_toNNReal _ (by positivity)]
        exact hcvar

/-- The scaled empirical variance has the chi-square law from Cochran. -/
theorem cochran_scaledSampleVariance_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (cochranScaledSampleVariance hn σ) = chiSquareLaw (n - 1) := by
  change (multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
      (fun x => (n - 1 : ℝ) * cochranSampleVariance hn x / σ ^ 2) = _
  exact cochran_sampleVariance_scaled_law hn m σ hσ

/-- Standardizing the mean and scaling the variance preserves their
independence. -/
theorem cochran_standardizedMean_scaledSampleVariance_independent
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    IndepFun (cochranStandardizedMean m σ)
      (cochranScaledSampleVariance hn σ)
      (multivariateGaussian
        (m • cochranOnesVector n)
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let c : ℝ := Real.sqrt n / σ
  have hsource := cochran_sampleMean_sampleVariance_independent hn m σ hσ
  have htransformed := hsource.comp
    (φ := fun y => c * (y - m))
    (ψ := fun y => (n - 1 : ℝ) * y / σ ^ 2)
    (by fun_prop) (by fun_prop)
  change IndepFun
    (fun x => (Real.sqrt n / σ) * (cochranEmpiricalMean n x - m))
    (fun x => (n - 1 : ℝ) * cochranSampleVariance hn x / σ ^ 2) μ at htransformed
  exact htransformed

/-- The quotient of the standardized sample mean and the square root of the
scaled sample variance has exactly the source's Student law. This is the
independent-normal/chi-square ratio definition. -/
theorem cochran_student_ratio_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun x => cochranStandardizedMean m σ x /
          Real.sqrt (cochranScaledSampleVariance hn σ x / (n - 1 : ℝ))) =
      cochranStudentLaw (n - 1) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := cochranStandardizedMean m σ
  let V : EuclideanSpace ℝ (Fin n) → ℝ := cochranScaledSampleVariance hn σ
  have hZ : μ.map Z = gaussianReal 0 1 := by
    simpa [μ, Z] using cochran_standardizedMean_law hn m σ hσ
  have hV : μ.map V = chiSquareLaw (n - 1) := by
    simpa [μ, V] using cochran_scaledSampleVariance_law hn m σ hσ
  have hIndep : IndepFun Z V μ := by
    simpa [μ, Z, V] using
      cochran_standardizedMean_scaledSampleVariance_independent hn m σ hσ
  have hZmeas : Measurable Z := by
    change Measurable (cochranStandardizedMean m σ)
    unfold cochranStandardizedMean cochranEmpiricalMean
    fun_prop
  have hVmeas : Measurable V := by
    change Measurable (cochranScaledSampleVariance hn σ)
    unfold cochranScaledSampleVariance cochranSampleVariance
      cochranSampleResidual cochranEmpiricalMean
    fun_prop
  have hPair := hIndep.map_prod_eq_prod_map_map hZmeas.aemeasurable hVmeas.aemeasurable
  let quotient : ℝ × ℝ → ℝ := fun z => z.1 / Real.sqrt (z.2 / (n - 1 : ℝ))
  have hQuotient : Measurable quotient := by
    change Measurable (fun z : ℝ × ℝ => z.1 / Real.sqrt (z.2 / (n - 1 : ℝ)))
    fun_prop
  have hPairMeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => (Z x, V x)) :=
    Measurable.prod hZmeas hVmeas
  calc
    μ.map (fun x => Z x / Real.sqrt (V x / (n - 1 : ℝ))) =
        (μ.map (fun x => (Z x, V x))).map quotient := by
          exact (Measure.map_map hQuotient hPairMeas).symm
    _ = ((μ.map Z).prod (μ.map V)).map quotient := by rw [hPair]
    _ = cochranStudentLaw (n - 1) := by
          rw [hZ, hV]
          simp [cochranStudentLaw, quotient, Nat.cast_sub (by omega : 1 ≤ n)]

/-- Pointwise, the independent-normal/chi-square ratio is the statistic
`√n (mₙ-m)/σₙ` written in the course. This also holds at zero empirical
variance, by Lean's totalized real division on both sides. -/
theorem cochran_studentStatistic_eq_ratio
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cochranStudentStatistic hn m x =
      cochranStandardizedMean m σ x /
        Real.sqrt (cochranScaledSampleVariance hn σ x / (n - 1 : ℝ)) := by
  let s := cochranSampleVariance hn x
  have hn1 : 0 < (n - 1 : ℝ) := by
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn1ne : (n - 1 : ℝ) ≠ 0 := hn1.ne'
  have hs : 0 ≤ s := by
    dsimp [s, cochranSampleVariance]
    exact div_nonneg (sq_nonneg _) hn1.le
  have hscaled :
      cochranScaledSampleVariance hn σ x / (n - 1 : ℝ) = s / σ ^ 2 := by
    dsimp [cochranScaledSampleVariance, s]
    field_simp [hn1ne]
  have hsqrt :
      Real.sqrt (cochranScaledSampleVariance hn σ x / (n - 1 : ℝ)) =
        Real.sqrt s / σ := by
    rw [hscaled, Real.sqrt_div hs, Real.sqrt_sq_eq_abs, abs_of_pos hσ]
  change Real.sqrt n * (cochranEmpiricalMean n x - m) / Real.sqrt s =
    ((Real.sqrt n / σ) * (cochranEmpiricalMean n x - m)) /
      Real.sqrt (cochranScaledSampleVariance hn σ x / (n - 1 : ℝ))
  rw [hsqrt]
  by_cases hs0 : s = 0
  · rw [hs0]
    simp
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hroot : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hspos).ne'
    field_simp [hroot, hσ.ne']

/-- The literal studentized statistic in the course has the ratio law used to
define `cochranStudentLaw`. -/
theorem cochran_studentStatistic_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (cochranStudentStatistic hn m) = cochranStudentLaw (n - 1) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  calc
    μ.map (cochranStudentStatistic hn m) =
        μ.map (fun x => cochranStandardizedMean m σ x /
          Real.sqrt (cochranScaledSampleVariance hn σ x / (n - 1 : ℝ))) := by
            apply Measure.map_congr
            exact Filter.Eventually.of_forall
              (cochran_studentStatistic_eq_ratio hn m σ hσ)
    _ = cochranStudentLaw (n - 1) := by
          exact cochran_student_ratio_law hn m σ hσ

end ProSto.Gaussian
