import ProSto.Poisson.InsurancePoissonCountCharacteristicTaylor

/-!
Full literal insurance-count CF/Taylor/Lévy proof, exam2025:394–403 under
the original model105–119. This is a proof of the count CLT by the printed
characteristic-function route, separate from the frozen unit/clock proofs.
All positive-time display equalities use the actual original-space count.
Time zero is explicitly a totalized zero fluctuation; the asymptotic variance
is the printed Poisson rate `μ`. No other insurance exam clauses are claimed.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal

noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}

def InsurancePoissonRuinDriftModel.count_fluctuation_probability_law
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨P.map (sourcePoissonFluctuation E rate t),
    (Measure.isProbabilityMeasure_map_iff (h.count_fluctuation_measurable t).aemeasurable).mpr inferInstance⟩

theorem InsurancePoissonRuinDriftModel.count_characteristic_taylor
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℝ≥0) (ht : 0 < t) (θ : ℝ) :
    charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
      Complex.exp (-((rate*θ^2 : ℝ) : ℂ)/2 + insurancePoissonCountCFScaledRemainder rate θ t) := by
  rw [h.count_characteristic_exponent t ht θ,
    insurancePoissonCountCFExponent_taylor_identity rate θ t ht]

theorem InsurancePoissonRuinDriftModel.count_characteristic_limit
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (θ : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ charFun (P.map (sourcePoissonFluctuation E rate t)) θ) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal rate)) θ)) := by
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    (insurancePoissonCountCFExponent_tendsto rate θ)
  have htarget : charFun (gaussianReal 0 (Real.toNNReal rate)) θ =
      Complex.exp (-((rate*θ^2 : ℝ) : ℂ)/2) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal rate h.rate_pos.le]
    push_cast
    ring_nf
  rw [htarget]
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (h.count_characteristic_exponent t ht θ).symm

theorem InsurancePoissonRuinDriftModel.count_centralLimit_via_characteristic_functions
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    Tendsto h.count_fluctuation_probability_law atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro t ht
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro θ
  exact (h.count_characteristic_limit θ).comp ht

theorem insurancePoissonCountCF_time_zero {Ω : Type*} (E : ℕ → Ω → ℝ)
    (rate : ℝ) (ω : Ω) : sourcePoissonFluctuation E rate 0 ω = 0 := by
  simp [sourcePoissonFluctuation]

theorem InsurancePoissonRuinDriftModel.count_characteristic_time_zero
    (_h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (θ : ℝ) :
    charFun (P.map (sourcePoissonFluctuation E rate 0)) θ = 1 := by
  have hz : sourcePoissonFluctuation E rate 0 = fun _ : Ω ↦ (0 : ℝ) :=
    funext (insurancePoissonCountCF_time_zero E rate)
  rw [hz]
  simp

theorem insurancePoissonCount_characteristic_full_source_proof
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ t : ℝ≥0, Measurable (sourcePoissonFluctuation E rate t)) ∧
    (∀ (t : ℝ≥0), 0 < t → ∀ θ : ℝ,
      charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
        Complex.exp (-(rate : ℂ)*(θ : ℂ)*(Real.sqrt (t : ℝ) : ℂ)*Complex.I) *
          insurancePoissonCountRawCF P E t (θ/Real.sqrt (t : ℝ)) ∧
      charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
        Complex.exp (-(rate : ℂ)*(θ : ℂ)*(Real.sqrt (t : ℝ) : ℂ)*Complex.I -
          ((rate*(t : ℝ) : ℝ) : ℂ)) *
            ∑' n : ℕ, insurancePoissonCountCFSeriesTerm (rate*(t : ℝ)) (θ/Real.sqrt (t : ℝ)) n ∧
      HasSum (insurancePoissonCountCFSeriesTerm (rate*(t : ℝ)) (θ/Real.sqrt (t : ℝ)))
        (Complex.exp (((rate*(t : ℝ) : ℝ) : ℂ)*Complex.exp (((θ/Real.sqrt (t : ℝ) : ℝ) : ℂ)*Complex.I))) ∧
      charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
        Complex.exp (insurancePoissonCountCFExponent rate θ t) ∧
      charFun (P.map (sourcePoissonFluctuation E rate t)) θ =
        Complex.exp (-((rate*θ^2 : ℝ) : ℂ)/2 + insurancePoissonCountCFScaledRemainder rate θ t)) ∧
    (∀ θ : ℝ, insurancePoissonCountCFExpRemainder θ =o[atTop]
      (fun t : ℝ≥0 ↦ insurancePoissonCountCFSmallArgument θ t ^ 2)) ∧
    (∀ θ : ℝ, insurancePoissonCountCFScaledRemainder rate θ =o[atTop]
      (fun _ : ℝ≥0 ↦ (1 : ℂ))) ∧
    (∀ θ : ℝ, Tendsto (fun t : ℝ≥0 ↦ charFun (P.map (sourcePoissonFluctuation E rate t)) θ)
      atTop (𝓝 (charFun (gaussianReal 0 (Real.toNNReal rate)) θ))) ∧
    (∀ θ : ℝ, charFun (P.map (sourcePoissonFluctuation E rate 0)) θ = 1) ∧
    Tendsto h.count_fluctuation_probability_law atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) := by
  refine ⟨h.count_fluctuation_measurable, ?_, insurancePoissonCountCFExpRemainder_littleO,
    insurancePoissonCountCFScaledRemainder_littleO_one rate, h.count_characteristic_limit,
    h.count_characteristic_time_zero, h.count_centralLimit_via_characteristic_functions⟩
  intro t ht θ
  exact ⟨h.count_characteristic_centering t ht θ, h.count_characteristic_series t ht θ,
    insurancePoissonCountCFSeries_hasSum _ _, h.count_characteristic_exponent t ht θ,
    h.count_characteristic_taylor t ht θ⟩

end ProSto.Poisson
