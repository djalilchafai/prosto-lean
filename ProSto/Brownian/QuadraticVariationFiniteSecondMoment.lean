import ProSto.Brownian.QuadraticVariationSecondMomentIntegral
import ProSto.Brownian.GaussianFourthMoment
import ProSto.Brownian.GaussianScaledLaw
import ProSto.Brownian.IndependentIncrementSquareCrossExpectation

/-!
# Finite second-moment calculation for Brownian quadratic variation

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 524–544. The
argument assembles the finite square expansion and its integrated form with
the Gaussian fourth-moment computation and independence factorization from
the preceding modules. The hypotheses expose the Brownian increment inputs:
mutual independence and the centered Gaussian law of each increment with
variance equal to its time-step. The deterministic time steps are
nonnegative and sum to `v-u`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

private theorem gaussian_increment_fourth_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → ℝ) (dt : ℝ) (hdt : 0 ≤ dt)
    (hLaw : HasLaw X (gaussianReal 0 dt.toNNReal) P) :
    ∫ ω, |X ω| ^ 4 ∂P = 3 * dt ^ 2 := by
  have hAbsFourth (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  let standard : ℝ → ℝ := id
  have hStandardLaw : HasLaw standard (gaussianReal 0 1) (gaussianReal 0 1) := by
    simp [standard]
  have hScaledLaw : HasLaw (fun z => Real.sqrt dt * standard z)
      (gaussianReal 0 dt.toNNReal) (gaussianReal 0 1) :=
    sqrt_mul_standard_gaussian_hasLaw (gaussianReal 0 1) standard hStandardLaw dt hdt
  have hGaussianIntegral :
      ∫ x, |x| ^ 4 ∂gaussianReal 0 dt.toNNReal = 3 * dt ^ 2 := by
    calc
      ∫ x, |x| ^ 4 ∂gaussianReal 0 dt.toNNReal =
          ∫ z, |Real.sqrt dt * standard z| ^ 4 ∂gaussianReal 0 1 := by
        exact (hScaledLaw.integral_comp
          (f := fun x : ℝ => |x| ^ 4) (by fun_prop)).symm
      _ = 3 * dt ^ 2 := by
        simpa only [standard, id_eq, hAbsFourth] using
          scaled_standard_gaussian_fourth_moment (gaussianReal 0 1) standard
            hStandardLaw dt hdt
  calc
    ∫ ω, |X ω| ^ 4 ∂P = ∫ x, |x| ^ 4 ∂gaussianReal 0 dt.toNNReal := by
      simpa using hLaw.integral_comp (f := fun x : ℝ => |x| ^ 4) (by fun_prop)
    _ = 3 * dt ^ 2 := hGaussianIntegral

private theorem gaussian_increment_square_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → ℝ) (dt : ℝ) (hdt : 0 ≤ dt)
    (hLaw : HasLaw X (gaussianReal 0 dt.toNNReal) P) :
    ∫ ω, |X ω| ^ 2 ∂P = dt := by
  have hMean : ∫ ω, X ω ∂P = 0 := by
    rw [hLaw.integral_eq, integral_id_gaussianReal]
  have hVariance : Var[X; P] = dt := by
    rw [hLaw.variance_eq, variance_id_gaussianReal]
    exact congrArg (fun r : ℝ≥0 => (r : ℝ)) (Real.toNNReal_of_nonneg hdt)
  have hMem : MemLp X 2 P := hLaw.hasGaussianLaw.memLp_two
  letI : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  rw [variance_eq_sub hMem] at hVariance
  simp only [hMean] at hVariance
  simpa [abs_pow] using hVariance

/-- The exact finite second-moment identity in the first item of `bmvar`.
For independent increments with laws `N(0, Δtᵢ)`, it gives the displayed
formula `E[Q²] = 2 Σ (Δtᵢ)² + (v-u)²`, where `Q = Σ |ΔBᵢ|²`.
-/
theorem quadratic_variation_second_moment_of_gaussian_independent_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (increment : ℕ → Ω → ℝ) (dt : ℕ → ℝ) (n : ℕ)
    (hIndependent : ∀ m, iIndepFun (fun i : Fin m => increment i) P)
    (hStepNonneg : ∀ i ∈ Finset.range n, 0 ≤ dt i)
    (hStepLaw : ∀ i ∈ Finset.range n,
      HasLaw (increment i) (gaussianReal 0 (dt i).toNNReal) P)
    (u v : ℝ)
    (hLength : (∑ i ∈ Finset.range n, dt i) = v - u) :
    (∫ ω, (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 ∂P) =
      2 * (∑ i ∈ Finset.range n, (dt i) ^ 2) + (v - u) ^ 2 := by
  have hFourth (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 4) P := by
    have hMem : MemLp (increment i) 4 P :=
      (hStepLaw i hi).hasGaussianLaw.memLp (by norm_num)
    exact hMem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hSquareIntegrable (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 2) P := by
    have hMem := (hStepLaw i hi).hasGaussianLaw.memLp_two
    exact hMem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hPairIndependent (i j : ℕ) (hi : i ∈ Finset.range n)
      (hj : j ∈ Finset.range n) (hij : i ≠ j) :
      (increment i) ⟂ᵢ[P] (increment j) := by
    let fi : Fin n := ⟨i, Finset.mem_range.1 hi⟩
    let fj : Fin n := ⟨j, Finset.mem_range.1 hj⟩
    have hfinNe : fi ≠ fj := by
      intro heq
      exact hij (congrArg Fin.val heq)
    simpa [fi, fj] using (hIndependent n).indepFun hfinNe
  have hCross (j : ℕ) (hj : j ∈ Finset.range n)
      (i : ℕ) (hi : i ∈ Finset.range j) :
      Integrable (fun ω => |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    have hi' : i ∈ Finset.range n := Finset.mem_range.2
      (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
    exact (independent_square_cross_expectation P (increment i) (increment j)
      (hPairIndependent i j hi' hj (ne_of_lt (Finset.mem_range.1 hi)))
      (hSquareIntegrable i hi') (hSquareIntegrable j hj)).1
  have hIntegrated := integral_quadratic_variation_sum_square P increment n hFourth hCross
  have hFourthValue (i : ℕ) (hi : i ∈ Finset.range n) :
      ∫ ω, |increment i ω| ^ 4 ∂P = 3 * (dt i) ^ 2 :=
    gaussian_increment_fourth_moment (increment i) (dt i) (hStepNonneg i hi)
      (hStepLaw i hi)
  have hSquareValue (i : ℕ) (hi : i ∈ Finset.range n) :
      ∫ ω, |increment i ω| ^ 2 ∂P = dt i :=
    gaussian_increment_square_integral (increment i) (dt i) (hStepNonneg i hi)
      (hStepLaw i hi)
  have hCrossValue (j : ℕ) (hj : j ∈ Finset.range n)
      (i : ℕ) (hi : i ∈ Finset.range j) :
      ∫ ω, |increment i ω| ^ 2 * |increment j ω| ^ 2 ∂P = dt i * dt j := by
    have hij : i ≠ j := ne_of_lt (Finset.mem_range.1 hi)
    have hPair := hPairIndependent i j
      (Finset.mem_range.2 (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)))
      hj hij
    have hFactor := independent_square_cross_expectation P
      (increment i) (increment j) hPair
      (hSquareIntegrable i (Finset.mem_range.2
        (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))))
      (hSquareIntegrable j hj)
    calc
      ∫ ω, |increment i ω| ^ 2 * |increment j ω| ^ 2 ∂P =
          (∫ ω, |increment i ω| ^ 2 ∂P) *
            (∫ ω, |increment j ω| ^ 2 ∂P) := hFactor.2
      _ = dt i * dt j := by
        rw [hSquareValue i (Finset.mem_range.2
          (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))),
          hSquareValue j hj]
  have hAlgebra :
      3 * (∑ i ∈ Finset.range n, (dt i) ^ 2) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j =
      2 * (∑ i ∈ Finset.range n, (dt i) ^ 2) +
        (∑ i ∈ Finset.range n, dt i) ^ 2 := by
    have hExpand := quadratic_variation_sum_square_expansion
      (fun i (_ : Unit) => Real.sqrt (dt i)) n Unit.unit
    have hSimplified :
        (∑ i ∈ Finset.range n, dt i) ^ 2 =
          (∑ i ∈ Finset.range n, (dt i) ^ 2) +
            2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j := by
      have hSum : (∑ i ∈ Finset.range n, |Real.sqrt (dt i)| ^ 2) =
          ∑ i ∈ Finset.range n, dt i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hStepNonneg i hi)]
      have hDiag : (∑ i ∈ Finset.range n, |Real.sqrt (dt i)| ^ 4) =
          ∑ i ∈ Finset.range n, (dt i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [show Real.sqrt (dt i) ^ 4 = (Real.sqrt (dt i) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (hStepNonneg i hi)]
      have hCross :
          (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
            |Real.sqrt (dt i)| ^ 2 * |Real.sqrt (dt j)| ^ 2) =
            ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        have hii : i ∈ Finset.range n := Finset.mem_range.2
          (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hStepNonneg i hii), Real.sq_sqrt (hStepNonneg j hj)]
      rw [hSum, hDiag, hCross] at hExpand
      exact hExpand
    rw [hSimplified]
    ring
  calc
    (∫ ω, (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 ∂P) =
        3 * (∑ i ∈ Finset.range n, (dt i) ^ 2) +
          2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j := by
      rw [hIntegrated]
      have hFourthSum :
          (∑ i ∈ Finset.range n, ∫ ω, |increment i ω| ^ 4 ∂P) =
            3 * (∑ i ∈ Finset.range n, (dt i) ^ 2) := by
        calc
          (∑ i ∈ Finset.range n, ∫ ω, |increment i ω| ^ 4 ∂P) =
              ∑ i ∈ Finset.range n, 3 * (dt i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hFourthValue i hi
          _ = 3 * (∑ i ∈ Finset.range n, (dt i) ^ 2) := by rw [← Finset.mul_sum]
      have hCrossSum :
          (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
            ∫ ω, |increment i ω| ^ 2 * |increment j ω| ^ 2 ∂P) =
            ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, dt i * dt j := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        exact hCrossValue j hj i hi
      rw [hFourthSum, hCrossSum]
    _ = 2 * (∑ i ∈ Finset.range n, (dt i) ^ 2) + (v - u) ^ 2 := by
      rw [hAlgebra, hLength]

/-- The centered second-moment estimate from `bmvar` (i). It follows from the
exact formula above and the partition bound `Δtᵢ ≤ mesh`; the hypotheses only
require independence of each finite prefix, matching the course's finite
partition increments.
-/
theorem quadratic_variation_centered_second_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (increment : ℕ → Ω → ℝ) (dt : ℕ → ℝ) (n : ℕ)
    (hProbability : IsProbabilityMeasure P)
    (hIndependent : ∀ m, iIndepFun (fun i : Fin m => increment i) P)
    (hStepNonneg : ∀ i ∈ Finset.range n, 0 ≤ dt i)
    (hStepLaw : ∀ i ∈ Finset.range n,
      HasLaw (increment i) (gaussianReal 0 (dt i).toNNReal) P)
    (u v mesh : ℝ) (hLength : (∑ i ∈ Finset.range n, dt i) = v - u)
    (hStepBound : ∀ i ∈ Finset.range n, dt i ≤ mesh) :
    ∫ ω, ((∑ i ∈ Finset.range n, |increment i ω| ^ 2) - (v - u)) ^ 2 ∂P ≤
      2 * mesh * (v - u) := by
  letI := hProbability
  let Q : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 2
  have hFourth (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 4) P := by
    have hMem : MemLp (increment i) 4 P :=
      (hStepLaw i hi).hasGaussianLaw.memLp (by norm_num)
    exact hMem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hSquareIntegrable (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 2) P := by
    have hMem := (hStepLaw i hi).hasGaussianLaw.memLp_two
    exact hMem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hPairIndependent (i j : ℕ) (hi : i ∈ Finset.range n)
      (hj : j ∈ Finset.range n) (hij : i ≠ j) :
      (increment i) ⟂ᵢ[P] (increment j) := by
    let fi : Fin n := ⟨i, Finset.mem_range.1 hi⟩
    let fj : Fin n := ⟨j, Finset.mem_range.1 hj⟩
    have hfinNe : fi ≠ fj := by
      intro heq
      exact hij (congrArg Fin.val heq)
    simpa [fi, fj] using (hIndependent n).indepFun hfinNe
  have hCross (j : ℕ) (hj : j ∈ Finset.range n)
      (i : ℕ) (hi : i ∈ Finset.range j) :
      Integrable (fun ω => |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    have hi' : i ∈ Finset.range n := Finset.mem_range.2
      (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
    exact (independent_square_cross_expectation P (increment i) (increment j)
      (hPairIndependent i j hi' hj (ne_of_lt (Finset.mem_range.1 hi)))
      (hSquareIntegrable i hi') (hSquareIntegrable j hj)).1
  have hFourthSum : Integrable
      (fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 4) P := by
    apply integrable_finsetSum
    intro i hi
    exact hFourth i hi
  have hCrossInner (j : ℕ) (hj : j ∈ Finset.range n) :
      Integrable (fun ω => ∑ i ∈ Finset.range j,
        |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    apply integrable_finsetSum
    intro i hi
    exact hCross j hj i hi
  have hCrossSum : Integrable
      (fun ω => ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
        |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    apply integrable_finsetSum
    intro j hj
    exact hCrossInner j hj
  have hExpanded : Integrable
      (fun ω => (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2) P := by
    have hRight : Integrable
        (fun ω => (∑ i ∈ Finset.range n, |increment i ω| ^ 4) +
          2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
            |increment i ω| ^ 2 * |increment j ω| ^ 2) P :=
      hFourthSum.add (hCrossSum.const_mul 2)
    apply hRight.congr
    filter_upwards with ω
    simpa [Q] using (quadratic_variation_sum_square_expansion increment n ω).symm
  have hQ : Integrable Q P := by
    change Integrable (fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 2) P
    apply integrable_finsetSum
    intro i hi
    exact hSquareIntegrable i hi
  have hQSquared : Integrable (fun ω => Q ω ^ 2) P := by
    simpa [Q] using hExpanded
  have hQMean : ∫ ω, Q ω ∂P = v - u := by
    calc
      ∫ ω, Q ω ∂P = ∑ i ∈ Finset.range n,
          ∫ ω, |increment i ω| ^ 2 ∂P := by
        simp only [Q]
        exact integral_finsetSum (Finset.range n) (fun i hi => hSquareIntegrable i hi)
      _ = ∑ i ∈ Finset.range n, dt i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact gaussian_increment_square_integral (increment i) (dt i)
          (hStepNonneg i hi) (hStepLaw i hi)
      _ = v - u := hLength
  have hQSecond := quadratic_variation_second_moment_of_gaussian_independent_increments
    increment dt n hIndependent hStepNonneg hStepLaw u v hLength
  have hCenteredMoment :
      ∫ ω, (Q ω - (v - u)) ^ 2 ∂P =
        (∫ ω, Q ω ^ 2 ∂P) - 2 * (v - u) * (∫ ω, Q ω ∂P) + (v - u) ^ 2 := by
    have hPoly : Integrable
        (fun ω => Q ω ^ 2 - (2 * (v - u)) * Q ω + (v - u) ^ 2) P := by
      exact (hQSquared.sub (hQ.const_mul _)).add (integrable_const _)
    have hPoint (ω : Ω) : (Q ω - (v - u)) ^ 2 =
        Q ω ^ 2 - (2 * (v - u)) * Q ω + (v - u) ^ 2 := by ring
    calc
      ∫ ω, (Q ω - (v - u)) ^ 2 ∂P =
          ∫ ω, Q ω ^ 2 - (2 * (v - u)) * Q ω + (v - u) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hPoint ω
      _ = (∫ ω, Q ω ^ 2 ∂P) -
          ∫ ω, (2 * (v - u)) * Q ω ∂P +
            ∫ ω, (v - u) ^ 2 ∂P := by
        have hAdd :
            ∫ ω, (Q ω ^ 2 - (2 * (v - u)) * Q ω) + (v - u) ^ 2 ∂P =
              (∫ ω, Q ω ^ 2 - (2 * (v - u)) * Q ω ∂P) +
                ∫ ω, (v - u) ^ 2 ∂P := by
          exact integral_add (hQSquared.sub (hQ.const_mul (2 * (v - u))))
            (integrable_const ((v - u) ^ 2))
        calc
          _ = (∫ ω, Q ω ^ 2 - (2 * (v - u)) * Q ω ∂P) +
              ∫ ω, (v - u) ^ 2 ∂P := by
            exact hAdd
          _ = _ := by
            rw [integral_sub hQSquared (hQ.const_mul (2 * (v - u)))]
      _ = (∫ ω, Q ω ^ 2 ∂P) -
          2 * (v - u) * (∫ ω, Q ω ∂P) + (v - u) ^ 2 := by
        rw [integral_const_mul, integral_const]
        simp [smul_eq_mul]
  have hSumSquares :
      (∑ i ∈ Finset.range n, (dt i) ^ 2) ≤ mesh * (v - u) := by
    calc
      (∑ i ∈ Finset.range n, (dt i) ^ 2) ≤
          ∑ i ∈ Finset.range n, mesh * dt i := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith [hStepNonneg i hi, hStepBound i hi]
      _ = mesh * (∑ i ∈ Finset.range n, dt i) := by rw [Finset.mul_sum]
      _ = mesh * (v - u) := by rw [hLength]
  rw [hCenteredMoment, hQSecond, hQMean]
  nlinarith [hSumSquares]

end ProSto.Brownian
