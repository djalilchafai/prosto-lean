import ProSto.Basics.StableLevyDyadicBands

/-! An actual independent product of the bounded annular compound models.
The original heavy-tailed probability space is not changed by defining
this auxiliary limiting model. No process law or moment is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

abbrev StableLevyBandSeriesSample := ℕ → StableLevyCompoundPathSample

def stableLevyDyadicBandInput (α p : ℝ) (j : ℕ) : Measure StableLevyCompoundPathSample :=
  stableLevyCompoundPathInput (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j)

def stableLevyBandSeriesInput (α p : ℝ) : Measure StableLevyBandSeriesSample :=
  Measure.infinitePi (stableLevyDyadicBandInput α p)

theorem stableLevyDyadicBandInput_probability (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    IsProbabilityMeasure (stableLevyDyadicBandInput α p j) := by
  haveI := stableLevyDyadicBandLaw_probability α p hα hp0 hp1 j
  exact stableLevyCompoundPathInput_probability _ _ (stableLevyDyadicBandRate_positive α p hα hp0 hp1 j)

theorem stableLevyBandSeriesInput_probability (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (stableLevyBandSeriesInput α p) := by
  letI (j : ℕ) := stableLevyDyadicBandInput_probability α p hα hp0 hp1 j
  change IsProbabilityMeasure (Measure.infinitePi (stableLevyDyadicBandInput α p))
  infer_instance

theorem stableLevyBandSeriesInput_eval (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    MeasurePreserving (fun z : StableLevyBandSeriesSample => z j) (stableLevyBandSeriesInput α p) (stableLevyDyadicBandInput α p j) := by
  letI (j : ℕ) := stableLevyDyadicBandInput_probability α p hα hp0 hp1 j
  exact measurePreserving_eval_infinitePi _ j

def stableLevyDyadicBandProcess (α p : ℝ) (j : ℕ) (z : StableLevyBandSeriesSample) (t : ℝ≥0) : ℝ :=
  stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) (z j) t

theorem stableLevyDyadicBandProcess_measurable (α p : ℝ) (j : ℕ) (t : ℝ≥0) :
    Measurable (fun z => stableLevyDyadicBandProcess α p j z t) :=
  (stableLevyCenteredCompoundPath_measurable _ _ t).comp (measurable_pi_apply j)

theorem stableLevyDyadicBandProcess_isCadlag (α p : ℝ) (j : ℕ) (z : StableLevyBandSeriesSample) :
    IsCadlag (stableLevyDyadicBandProcess α p j z) := stableLevyCenteredCompoundPath_isCadlag _ _ _

theorem stableLevyDyadicBandProcess_independent (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ → ℝ≥0) :
    iIndepFun (fun j z => stableLevyDyadicBandProcess α p j z (t j)) (stableLevyBandSeriesInput α p) := by
  letI (j : ℕ) := stableLevyDyadicBandInput_probability α p hα hp0 hp1 j
  exact iIndepFun_infinitePi (P := stableLevyDyadicBandInput α p)
    (X := fun j ω => stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) ω (t j))
    (fun j => stableLevyCenteredCompoundPath_measurable _ _ _)

theorem stableLevyDyadicBandProcess_maximum_energy (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) (T : ℝ≥0) :
    (∫⁻ z : StableLevyBandSeriesSample,
      stableLevyCenteredCompoundCompactMaximum (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) T (z j)
      ∂stableLevyBandSeriesInput α p) ≤ ENNReal.ofReal (4*(T : ℝ)*((α/(2-α))*(stableLevyDyadicRadius j)^(2-α))) := by
  have he := (stableLevyBandSeriesInput_eval α p hα hp0 hp1 j).map_eq
  have hm := stableLevyCenteredCompoundCompactMaximum_measurable (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) T
  have hInt : (∫⁻ z : StableLevyBandSeriesSample,
      stableLevyCenteredCompoundCompactMaximum (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) T (z j)
      ∂stableLevyBandSeriesInput α p) =
      ∫⁻ ω,stableLevyCenteredCompoundCompactMaximum (stableLevyDyadicBandLaw α p j) (stableLevyDyadicBandRate α p j) T ω
      ∂stableLevyDyadicBandInput α p j := by
    rw [← he,lintegral_map hm (measurable_pi_apply j)]
  rw [hInt]
  exact stableLevyBand_compact_maximum_lintegral_le α p _ _ hα hα2 hp0 hp1 (stableLevyDyadicRadius_pos _) (stableLevyDyadicRadius_lt _) T

end ProSto.Basics
