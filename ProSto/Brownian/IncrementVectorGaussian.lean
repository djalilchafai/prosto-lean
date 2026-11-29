import ProSto.Gaussian.AffineStability

/-!
# Gaussianity of a finite vector of Brownian increments

Source: `ch-brownien.tex`, proof of Theorem `bmcov`, reverse implication,
lines 299–305. The course obtains the increment vector from
`(X_{t₀},…,X_{tₙ})` by the linear map whose `k`th coordinate is
`x_{k+1} - x_k`.

The indices use `Fin (n + 1)` for values and `Fin n` for increments. The
ordered times and their initial value are explicit hypotheses. The map is
implemented as a continuous linear map and applied to the value vector using
the affine Gaussian stability result.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Brownian

/-- The finite difference map taking `(x₀,…,xₙ)` to
`(x₁-x₀,…,xₙ-xₙ₋₁)`. -/
def differenceMap {n : ℕ} :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ => ℝ) k.succ -
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ => ℝ) k.castSucc

/-- Coordinate formula for `differenceMap`. -/
theorem differenceMap_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin n) :
    differenceMap x k = x k.succ - x k.castSucc := by
  simp [differenceMap]

/-- If the finite vector of process values is jointly Gaussian, then its
successive difference vector is jointly Gaussian. This is the exact linear
image step used in `ch-brownien.tex:299–305`.

For `time : Fin (n+1) → ℝ`, `time 0 = 0` and strict monotonicity encode
`0=t₀<t₁<…<tₙ`; coordinate `k` of the output is
`B (time k.succ) - B (time k.castSucc)`. -/
theorem incrementVector_hasGaussianLaw_of_valueVector
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) (time : Fin (n + 1) → ℝ) (B : ℝ → Ω → ℝ)
    (hOrdered : StrictMono time) (hInitial : time 0 = 0)
    (hValues : HasGaussianLaw (fun ω k => B (time k) ω) P) :
    HasGaussianLaw
      (fun ω (k : Fin n) => B (time k.succ) ω - B (time k.castSucc) ω) P := by
  have _positiveNumberOfIncrements := hn
  have _timesAreStrictlyOrdered := hOrdered
  have _startsAtZero := hInitial
  have hImage : HasGaussianLaw
      (fun ω => differenceMap (fun (k : Fin (n + 1)) => B (time k) ω)) P := by
    simpa using
      ProSto.Gaussian.affine_image_hasGaussianLaw hValues differenceMap 0
  apply hImage.congr
  filter_upwards with ω
  funext (k : Fin n)
  exact differenceMap_apply _ _

end ProSto.Brownian
