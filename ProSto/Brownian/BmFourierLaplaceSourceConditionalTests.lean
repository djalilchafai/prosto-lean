import ProSto.Brownian.BmFourierLaplaceGaussianTests
import ProSto.Brownian.BmdmSourceIncrementMoments

/-! The forward vector Fourier/Laplace conditional tests derived directly
from the original single-increment law and independence of the supplied past. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceBrownian_conditional_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t)
    (g : (Fin d → ℝ) → E) (hg : Measurable g) :
    P[(fun ω => g (B t ω-B s ω)) | F s] =ᵐ[P]
      fun _ => ∫ x, g x ∂sourceBrownianGaussian d (t-s) := by
  let D := fun ω => B t ω-B s ω
  have hD : Measurable D := ((hB.adapted t).mono (F.le t) le_rfl).sub
    ((hB.adapted s).mono (F.le s) le_rfl)
  have hs : StronglyMeasurable[MeasurableSpace.comap D inferInstance] (fun ω => g (D ω)) :=
    (hg.comp (comap_measurable D)).stronglyMeasurable
  have h := condExp_indep_eq hD.comap_le (F.le s) hs (hB.increment_indep_le s t hst)
  have hi : (∫ ω, g (D ω) ∂P) = ∫ x, g x ∂sourceBrownianGaussian d (t-s) :=
    (hB.increment_law_le s t hst).integral_comp (f := g) hg.aestronglyMeasurable
  simpa only [hi] using h

theorem sourceBrownian_conditional_fourier
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t)
    (freq : Fin d → ℝ) :
    P[(fun ω => Complex.exp ((sourceBrownianDot freq (B t ω-B s ω) : ℂ)*Complex.I)) | F s] =ᵐ[P]
      fun _ => Complex.exp (-(((t : ℝ)-(s : ℝ))*sourceBrownianFrequencySquare freq/2 : ℂ)) := by
  have h := sourceBrownian_conditional_test hB s t hst
    (fun x => Complex.exp ((sourceBrownianDot freq x : ℂ)*Complex.I)) (by
      unfold sourceBrownianDot
      fun_prop)
  simpa only [sourceBrownianGaussian_fourier_integral, NNReal.coe_sub hst,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub] using h

theorem sourceBrownian_conditional_laplace
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t)
    (freq : Fin d → ℝ) :
    P[(fun ω => Real.exp (sourceBrownianDot freq (B t ω-B s ω))) | F s] =ᵐ[P]
      fun _ => Real.exp (((t : ℝ)-(s : ℝ))*sourceBrownianFrequencySquare freq/2) := by
  have h := sourceBrownian_conditional_test hB s t hst
    (fun x => Real.exp (sourceBrownianDot freq x)) (by unfold sourceBrownianDot; fun_prop)
  simpa only [sourceBrownianGaussian_laplace_integral, NNReal.coe_sub hst] using h

end ProSto.Brownian
