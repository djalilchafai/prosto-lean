import ProSto.Gaussian.DarmoisSkitovichFiniteDifference

/-! Actual local mixed-difference annihilation from the source independence
hypotheses. All four corner equations follow from the derived local equation;
no global logarithm/nonvanishing or polynomial premise is inserted. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichLogSum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ι → Ω → ℝ) (a b : ι → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i, darmoisSkitovichLogModulus (P.map (X i)) (a i*z.1 + b i*z.2)

theorem darmoisSkitovich_actual_mixed_difference_equation {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) :
    ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0,0),
      darmoisSkitovichDifference (z.2.1,0)
        (darmoisSkitovichDifference (0,z.2.2)
          (darmoisSkitovichLogSum P X a b)) z.1 = 0 := by
  have he := darmoisSkitovich_actual_local_log_equation P X hm hi a b hab
  have h₀ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1)
      (𝓝 (0,0)) (𝓝 (0,0)) := continuous_fst.tendsto (0,0)
  have h₁ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (z.2.1,0))
      (𝓝 (0,0)) (𝓝 (0,0)) := by
    have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (z.2.1,0)) := by fun_prop
    simpa using hc.tendsto (0,0)
  have h₂ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (0,z.2.2))
      (𝓝 (0,0)) (𝓝 (0,0)) := by
    have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (0,z.2.2)) := by fun_prop
    simpa using hc.tendsto (0,0)
  have h₃ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (z.2.1,0) + (0,z.2.2))
      (𝓝 (0,0)) (𝓝 (0,0)) := by
    have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + (z.2.1,0) + (0,z.2.2)) := by fun_prop
    simpa using hc.tendsto (0,0)
  filter_upwards [h₀.eventually he, h₁.eventually he, h₂.eventually he, h₃.eventually he]
    with z he₀ he₁ he₂ he₃
  change (darmoisSkitovichLogSum P X a b (z.1+(z.2.1,0)+(0,z.2.2)) -
    darmoisSkitovichLogSum P X a b (z.1+(z.2.1,0))) -
    (darmoisSkitovichLogSum P X a b (z.1+(0,z.2.2)) -
      darmoisSkitovichLogSum P X a b z.1) = 0
  rw [show darmoisSkitovichLogSum P X a b (z.1+(z.2.1,0)+(0,z.2.2)) = _ from he₃,
    show darmoisSkitovichLogSum P X a b (z.1+(z.2.1,0)) = _ from he₁,
    show darmoisSkitovichLogSum P X a b (z.1+(0,z.2.2)) = _ from he₂,
    show darmoisSkitovichLogSum P X a b z.1 = _ from he₀]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  ring

end ProSto.Gaussian
