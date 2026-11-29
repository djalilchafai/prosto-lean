import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.PpsSourceLongTimeCentralLimit

/-! The literal characteristic-function equalities in the exam solution,
`examen-prosto-2025-2026.tex:394–401`, for the actual original insurance
Poisson count. The rate parameter is the printed `μ`, not the claim mean `λ`.
The infinite series is proved summable; no Poisson marginal is assumed.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal

noncomputable section
namespace ProSto.Poisson

def insurancePoissonCountCFSeriesTerm (r u : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((u : ℂ)*(n : ℂ)*Complex.I) * (r : ℂ)^n / (n.factorial : ℂ)

theorem insurancePoissonCountCFSeries_hasSum (r u : ℝ) :
    HasSum (insurancePoissonCountCFSeriesTerm r u)
      (Complex.exp ((r : ℂ)*Complex.exp ((u : ℂ)*Complex.I))) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp ((r : ℂ)*Complex.exp ((u : ℂ)*Complex.I))
  rw [← exp_eq_exp_ℂ] at hs
  convert hs using 1
  funext n
  have he : Complex.exp ((u : ℂ)*(n : ℂ)*Complex.I) =
      Complex.exp ((u : ℂ)*Complex.I)^n := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [insurancePoissonCountCFSeriesTerm, he, mul_pow]
  ring

def insurancePoissonCountRawCF {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Ω → ℝ) (t : ℝ≥0) (u : ℝ) : ℂ :=
  ∫ ω, Complex.exp ((u : ℂ)*(sourcePoissonCount (fun i ↦ E i ω) t : ℂ)*Complex.I) ∂P

def insurancePoissonCountCFExponent (rate θ : ℝ) (t : ℝ≥0) : ℂ :=
  -(rate : ℂ)*(θ : ℂ)*(Real.sqrt (t : ℝ) : ℂ)*Complex.I -
    ((rate*(t : ℝ) : ℝ) : ℂ) +
    ((rate*(t : ℝ) : ℝ) : ℂ)*Complex.exp (((θ/Real.sqrt (t : ℝ) : ℝ) : ℂ)*Complex.I)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}

theorem InsurancePoissonRuinDriftModel.count_raw_characteristic_series
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (u : ℝ) :
    insurancePoissonCountRawCF P E t u =
      Complex.exp (-((rate*(t : ℝ) : ℝ) : ℂ)) *
        ∑' n : ℕ, insurancePoissonCountCFSeriesTerm (rate*(t : ℝ)) u n := by
  have hlaw := sourcePoisson_count_has_poisson_law P E h.wait_measurable rate h.rate_pos
    h.wait_law h.wait_independent (t : ℝ) t.prop
  have he := hlaw.integral_comp (f := fun n : ℕ ↦ Complex.exp ((u : ℂ)*(n : ℂ)*Complex.I))
    (by fun_prop)
  dsimp only [Function.comp_def] at he
  unfold insurancePoissonCountRawCF
  change (∫ ω, Complex.exp ((u : ℂ)*(sourcePoissonCount (fun i ↦ E i ω) t : ℂ)*Complex.I) ∂P) = _
  rw [he]
  erw [integral_poissonMeasure]
  rw [← tsum_mul_left]
  congr 1
  funext n
  simp only [RCLike.real_smul_eq_coe_mul, insurancePoissonCountCFSeriesTerm]
  change (((Real.exp (-(rate*(t : ℝ))) * (rate*(t : ℝ))^n / (n.factorial : ℝ) : ℝ) : ℂ) *
    Complex.exp ((u : ℂ)*(n : ℂ)*Complex.I)) = _
  push_cast
  ring

theorem InsurancePoissonRuinDriftModel.count_fluctuation_measurable
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) : Measurable (sourcePoissonFluctuation E rate t) := by
  unfold sourcePoissonFluctuation
  have hc := (measurable_sourcePoissonCount (t : ℝ)).comp (measurable_pi_iff.mpr h.wait_measurable)
  fun_prop

theorem InsurancePoissonRuinDriftModel.count_characteristic_centering
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ht : 0 < t) (θ : ℝ) :
    charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
      Complex.exp (-(rate : ℂ)*(θ : ℂ)*(Real.sqrt (t : ℝ) : ℂ)*Complex.I) *
        insurancePoissonCountRawCF P E t (θ/Real.sqrt (t : ℝ)) := by
  have hm : Measurable (sourcePoissonFluctuation E rate t) := h.count_fluctuation_measurable t
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  unfold insurancePoissonCountRawCF
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [← Complex.exp_add]
  congr 1
  unfold sourcePoissonFluctuation
  push_cast
  have hs : (Real.sqrt (t : ℝ))^2 = (t : ℝ) := Real.sq_sqrt t.prop
  have hn : (Real.sqrt (t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ)<t from ht)).ne'
  have htC : (t : ℂ) = (Real.sqrt (t : ℝ) : ℂ)^2 := by exact_mod_cast hs.symm
  rw [htC]
  field_simp
  <;> ring

theorem InsurancePoissonRuinDriftModel.count_characteristic_series
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ht : 0 < t) (θ : ℝ) :
    charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
      Complex.exp (-(rate : ℂ)*(θ : ℂ)*(Real.sqrt (t : ℝ) : ℂ)*Complex.I -
        ((rate*(t : ℝ) : ℝ) : ℂ)) *
          ∑' n : ℕ, insurancePoissonCountCFSeriesTerm (rate*(t : ℝ)) (θ/Real.sqrt (t : ℝ)) n := by
  rw [h.count_characteristic_centering t ht θ, h.count_raw_characteristic_series]
  rw [← mul_assoc, ← Complex.exp_add]
  simp only [sub_eq_add_neg]

theorem InsurancePoissonRuinDriftModel.count_characteristic_exponent
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ht : 0 < t) (θ : ℝ) :
    charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
      Complex.exp (insurancePoissonCountCFExponent rate θ t) := by
  rw [h.count_characteristic_series t ht θ,
    (insurancePoissonCountCFSeries_hasSum (rate*(t : ℝ)) (θ/Real.sqrt (t : ℝ))).tsum_eq,
    ← Complex.exp_add]
  rfl

end ProSto.Poisson
