import ProSto.Gaussian.DarmoisSkitovichActualFunctionalEquation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Local logarithmic modulus equation derived from actual independence.
Nonvanishing is derived near zero, not assumed globally. A prerequisite only;
no polynomial or Gaussian characterization is asserted here. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichLogModulus (μ : Measure ℝ) (t : ℝ) : ℝ :=
  Real.log ‖charFun μ t‖

theorem darmoisSkitovich_charFun_eventually_ne_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᶠ t in 𝓝 (0 : ℝ), charFun μ t ≠ 0 := by
  apply continuous_charFun.continuousAt.eventually_ne
  simp

theorem darmoisSkitovich_local_nonvanishing {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (a b : ι → ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ∀ i,
      charFun (μ i) (a i * z.1 + b i * z.2) ≠ 0 ∧
      charFun (μ i) (a i * z.1) ≠ 0 ∧ charFun (μ i) (b i * z.2) ≠ 0 := by
  apply eventually_all.mpr
  intro i
  have h := darmoisSkitovich_charFun_eventually_ne_zero (μ i)
  have h₁ : Tendsto (fun z : ℝ × ℝ => a i * z.1 + b i * z.2)
      (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × ℝ => a i * z.1 + b i * z.2) := by fun_prop
    simpa using hc.tendsto (0,0)
  have h₂ : Tendsto (fun z : ℝ × ℝ => a i * z.1) (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × ℝ => a i * z.1) := by fun_prop
    simpa using hc.tendsto (0,0)
  have h₃ : Tendsto (fun z : ℝ × ℝ => b i * z.2) (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × ℝ => b i * z.2) := by fun_prop
    simpa using hc.tendsto (0,0)
  exact (h₁.eventually h).and ((h₂.eventually h).and (h₃.eventually h))

theorem darmoisSkitovich_actual_local_log_equation {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0),
      (∑ i, darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1 + b i*z.2)) =
        (∑ i, darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1)) +
        (∑ i, darmoisSkitovichLogModulus (P.map (X i)) (b i*z.2)) := by
  classical
  letI (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  filter_upwards [darmoisSkitovich_local_nonvanishing (fun i => P.map (X i)) a b]
    with z hz
  have he := congrArg (fun w : ℂ => Real.log ‖w‖)
    (darmoisSkitovich_actual_functional_equation P X hm hi a b hab z.1 z.2)
  simp only [norm_mul, norm_prod] at he
  rw [Real.log_mul
    (Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hz i).2.1)
    (Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hz i).2.2),
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hz i).1),
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hz i).2.1),
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hz i).2.2)] at he
  exact he

end ProSto.Gaussian
