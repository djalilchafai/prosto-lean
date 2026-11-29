import ProSto.Brownian.HittingLawRemarksScaling
import ProSto.Gaussian.CochranChiSquareCoordinateSum

/-! Explicit inverse-chi-square meaning: chi-square with one degree of
freedom is the square of an actual standard Gaussian; the hit law is the
scaled reciprocal of that square. Zero level is a Dirac atom, not a density. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

def hittingChiSquareOneLaw : Measure ℝ := (gaussianReal 0 1).map (fun x : ℝ => x^2)

instance hittingChiSquareOneLaw_probability : IsProbabilityMeasure hittingChiSquareOneLaw := by
  unfold hittingChiSquareOneLaw
  infer_instance

theorem hittingChiSquareOneLaw_eq_source_chiSquare :
    hittingChiSquareOneLaw=ProSto.Gaussian.chiSquareLaw 1 := by
  rw [ProSto.Gaussian.chiSquareLaw_eq_product_sum_squares]
  have he : (fun z : Fin 1 → ℝ => ∑ i : Fin 1,z i^2)=
      (fun x : ℝ => x^2) ∘ (fun z : Fin 1 → ℝ => z 0) := by
    funext z
    simp
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq]
  rfl

theorem levyGaussianInverseLaw_inverse_chi_square (a : ℝ) :
    levyGaussianInverseLaw a = hittingChiSquareOneLaw.map (fun x => a^2/x) := by
  rw [hittingChiSquareOneLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem brownian_actual_hitting_zero_atom {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    brownianLevelHittingReal B 0 =ᵐ[P] 0 := by
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
  have hle := brownianLevelHittingTime_le_of_hit B 0 ω 0 hz
  have heq : brownianLevelHittingTime B 0 ω=0 := le_antisymm hle zero_le
  simp [brownianLevelHittingReal,heq]

theorem brownian_actual_hitting_zero_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    Integrable (brownianLevelHittingReal B 0) P ∧
      (∫ ω, brownianLevelHittingReal B 0 ω ∂P)=0 ∧
      (∫⁻ ω, ENNReal.ofReal (brownianLevelHittingReal B 0 ω) ∂P)=0 := by
  have he := brownian_actual_hitting_zero_atom P B hB
  have hi : Integrable (fun _ : Ω => (0:ℝ)) P := integrable_const 0
  refine ⟨hi.congr he.symm,?_,?_⟩
  · simpa using integral_congr_ae he
  · simpa using lintegral_congr_ae (he.mono fun ω hω => congrArg ENNReal.ofReal hω)

theorem brownian_actual_hitting_zero_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    P.map (brownianLevelHittingReal B 0)=Measure.dirac (0:ℝ) := by
  rw [bmdens_zero_level_law P hB]
  simp

/-- Boundary to extending the positive-level density statement to a=0:
the actual law is atomic, whereas the displayed zero-level profile is zero. -/
theorem brownian_actual_hitting_zero_not_displayed_density {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    P.map (brownianLevelHittingReal B 0) ≠ volume.withDensity (brownianLevyDensity 0) := by
  rw [brownian_actual_hitting_zero_law P B hB]
  have he : brownianLevyDensity 0=(fun _ : ℝ => (0:ℝ≥0∞)) := by
    funext t
    simp [brownianLevyDensity,brownianLevyDensityReal]
  rw [he]
  change Measure.dirac (0:ℝ) ≠ volume.withDensity (0:ℝ → ℝ≥0∞)
  rw [withDensity_zero]
  intro h
  have hh := congrArg (fun μ : Measure ℝ => μ univ) h
  simp at hh

end ProSto.Brownian
