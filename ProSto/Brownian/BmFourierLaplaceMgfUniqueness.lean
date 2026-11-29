import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The law-determining Laplace test family used in bmfourierlaplace.
Equality on the real line extends to the imaginary axis inside the genuine
integrability strip before characteristic-function uniqueness is applied. -/
open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

theorem source_law_eq_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (he : mgf X P = mgf id ν) : P.map X=ν := by
  apply Measure.ext_of_charFun
  funext u
  have h : complexMGF X P ((u : ℂ)*Complex.I) = complexMGF id ν ((u : ℂ)*Complex.I) :=
    eqOn_complexMGF_of_mgf he (by simpa using h0)
  simpa only [complexMGF_mul_I hX, complexMGF_id_mul_I] using h

theorem source_gaussian_law_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P)
    (mean : ℝ) (variance : ℝ≥0)
    (he : ∀ u : ℝ, mgf X P u = Real.exp (mean*u+(variance : ℝ)*u^2/2)) :
    HasLaw X (gaussianReal mean variance) P := by
  have hfull : integrableExpSet X P = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro u
    change Integrable (fun ω => Real.exp (u*X ω)) P
    apply mgf_pos_iff.mp
    rw [he]
    exact Real.exp_pos _
  have hmgf : mgf X P = mgf id (gaussianReal mean variance) := by
    rw [mgf_id_gaussianReal]
    exact funext he
  exact ⟨hX, source_law_eq_of_mgf P X hX (gaussianReal mean variance)
    (by rw [hfull]; simp) hmgf⟩

end ProSto.Brownian
