import ProSto.Basics.StableLevyIndependentProducts
import ProSto.Basics.StableLevyProcessSemigroupLaws

/-! The Fourier martingale of actual independent stable increments. The
normalizing factor, mean one and pointwise norm bound are derived from
the constructed stable laws, rather than required as target contracts. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFourierFactor (α p θ : ℝ) (d : ℝ≥0) (x : ℝ) : ℂ :=
  Complex.exp (-((d : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*
    Complex.exp (((θ*x : ℝ) : ℂ)*Complex.I)

theorem stableLevyFourierFactor_continuous (α p θ : ℝ) (d : ℝ≥0) :
    Continuous (stableLevyFourierFactor α p θ d) := by unfold stableLevyFourierFactor;fun_prop

theorem stableLevyFourierFactor_norm (α p θ : ℝ) (d : ℝ≥0) (x : ℝ) :
    ‖stableLevyFourierFactor α p θ d x‖ =
      Real.exp (-(d : ℝ)*(stableLevyContinuousCharacteristicExponent α p θ).re) := by
  simp [stableLevyFourierFactor,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem stableLevyFourierFactor_integral (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℝ≥0) :
    (∫ x, stableLevyFourierFactor α p θ d x
      ∂stableLevyProcessMarginal α p hα hα2 hp0 hp1 d) = 1 := by
  unfold stableLevyFourierFactor
  rw [integral_const_mul]
  have he : (∫ x : ℝ, Complex.exp (((θ*x : ℝ) : ℂ)*Complex.I)
      ∂stableLevyProcessMarginal α p hα hα2 hp0 hp1 d) =
      charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 d) θ := by
    rw [charFun_apply]
    congr 1
  rw [he,stableLevyProcessMarginal_characteristic,← Complex.exp_add]
  simp

theorem stableLevy_fourier_factor_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (α p θ : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : ℕ → ℝ≥0)
    (hl : ∀ n, HasLaw (X n) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (d n)) P) :
    Martingale (stableLevyIndependentProduct X (fun n => stableLevyFourierFactor α p θ (d n)))
      (ProSto.Martingales.simpleWalkIncrementFiltration X hm) P := by
  apply stableLevy_independent_product_martingale P X hm hi _
    (fun n => (stableLevyFourierFactor_continuous α p θ (d n)).measurable)
    (fun n => ⟨Real.exp (-(d n : ℝ)*(stableLevyContinuousCharacteristicExponent α p θ).re),
      (Real.exp_pos _).le⟩)
    (fun n x => (stableLevyFourierFactor_norm α p θ (d n) x).le)
  intro n
  have hh := (hl n).integral_comp (stableLevyFourierFactor_continuous α p θ (d n)).aestronglyMeasurable
  exact hh.trans (stableLevyFourierFactor_integral α p θ hα hα2 hp0 hp1 (d n))

end ProSto.Basics
