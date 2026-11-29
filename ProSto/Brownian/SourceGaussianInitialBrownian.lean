import ProSto.Brownian.FrenchBrownianInitialProcessIndependence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Gaussianity of Brownian motion with an independent Gaussian initial value
(`ch-brownien.tex`, lines 260–261). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Every finite family of values of a French Brownian motion is jointly Gaussian
when its initial value is Gaussian. The French definition includes independence
of the initial value and centered increments. -/
theorem IsFrenchSourceBrownian.isGaussianProcess_of_gaussian_initial
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    (h₀ : HasGaussianLaw (B 0) P) : IsGaussianProcess B P := by
  classical
  constructor
  intro I
  have hC := hB.toIsEnglishSourceBrownian.center_isGaussianProcess.hasGaussianLaw I
  have hI := hB.initial_independent_centered_family (fun i : I => i.val)
  have hPair := IndepFun.hasGaussianLaw h₀ hC hI
  let restore : ((Fin d → ℝ) × (I → Fin d → ℝ)) →L[ℝ] (I → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.fst ℝ _ _ +
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have h := hPair.map_fun restore
  convert h using 1
  funext ω i j
  change B i.val ω j = B 0 ω j + (B i.val ω j - B 0 ω j)
  abel

end ProSto.Brownian
