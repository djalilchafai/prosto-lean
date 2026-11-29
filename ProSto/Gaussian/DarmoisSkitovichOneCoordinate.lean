import ProSto.Gaussian.DarmoisSkitovichCharacteristicFactorization
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The one-coordinate boundary of the source assertion, with no moment
assumption. Independence of two invertible scalings forces a Dirac law.
This boundary does not replace the unrestricted finite-dimensional theorem. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_self_independent_dirac {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : AEMeasurable X P) (hi : IndepFun X X P) :
    ∃ m : ℝ, P.map X = Measure.dirac m := by
  letI : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  letI : IsZeroOneMeasure (P.map X) := ⟨by
    intro s hs
    rw [Measure.map_apply_of_aemeasurable hm hs]
    exact measure_eq_zero_or_one_of_indep_self
      (show Indep (MeasurableSpace.comap X inferInstance)
        (MeasurableSpace.comap X inferInstance) P from hi)
      ((show @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X from
        measurable_iff_comap_le.mpr le_rfl) hs)⟩
  exact IsZeroOneMeasure.exists_eq_dirac

theorem darmoisSkitovich_independent_scalings_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : AEMeasurable X P) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : IndepFun (fun ω => a * X ω) (fun ω => b * X ω) P) :
    HasGaussianLaw X P := by
  have hh := hi.comp (show Measurable (fun y : ℝ => y / a) by fun_prop)
    (show Measurable (fun y : ℝ => y / b) by fun_prop)
  have hself : IndepFun X X P := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ ha,
      mul_div_cancel_left₀ _ hb] using hh
  obtain ⟨m, hdirac⟩ := darmoisSkitovich_self_independent_dirac P X hm hself
  exact HasLaw.hasGaussianLaw ⟨hm, hdirac⟩

theorem darmoisSkitovich_dimension_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 1 → Ω → ℝ)
    (hm : ∀ i, AEMeasurable (X i) P) (a b : Fin 1 → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P)
    (hcoeff : a 0 * b 0 ≠ 0) : HasGaussianLaw (X 0) P := by
  have hh : IndepFun (fun ω => a 0 * X 0 ω) (fun ω => b 0 * X 0 ω) P := by
    have he (c : Fin 1 → ℝ) : darmoisSkitovichLinearForm c X =
        fun ω => c 0 * X 0 ω := by
      funext ω
      simp [darmoisSkitovichLinearForm]
    simpa only [he] using hab
  exact darmoisSkitovich_independent_scalings_gaussian P (X 0) (hm 0) (a 0) (b 0)
    (mul_ne_zero_iff.mp hcoeff).1 (mul_ne_zero_iff.mp hcoeff).2 hh

theorem darmoisSkitovich_dimension_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin 0 → Ω → ℝ) (a b : Fin 0 → ℝ) :
    ∀ i, a i * b i ≠ 0 → HasGaussianLaw (X i) P := by
  intro i
  exact Fin.elim0 i

end ProSto.Gaussian
