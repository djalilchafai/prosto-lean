import ProSto.Basics.StableLevyExponentLawConstruction

/-! The actual law constructed from finite jump approximations, and its
weak approximation theorem. The alpha/balance hypotheses are explicit;
no attraction theorem is claimed at excluded alpha boundaries. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyExponentLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbabilityMeasure ℝ :=
  (stableLevyExponentLaw_exists α p hα hα2 hp0 hp1).choose

theorem stableLevyExponentLaw_characteristic (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    charFun (stableLevyExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) t =
      Complex.exp (stableLevyCharacteristicExponent α p t) := by
  exact (stableLevyExponentLaw_exists α p hα hα2 hp0 hp1).choose_spec t

def stableLevyTruncatedProbabilityMeasure (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) : ProbabilityMeasure ℝ :=
  ⟨stableLevyTruncatedProbabilityApproximation α p ε,
    stableLevyTruncatedProbabilityApproximation_probability α p ε hα hp0 hp1 hε⟩

theorem stableLevyTruncatedProbabilityApproximation_weak_limit (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => stableLevyTruncatedProbabilityMeasure α p (ε n) hα hp0 hp1 (hεpos n))
      atTop (𝓝 (stableLevyExponentLaw α p hα hα2 hp0 hp1)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun n => charFun (stableLevyTruncatedProbabilityApproximation α p (ε n)) t)
    atTop _
  simp_rw [stableLevyTruncatedProbabilityApproximation_characteristic α p _ t
    hα hp0 hp1 (hεpos _)]
  rw [stableLevyExponentLaw_characteristic α p t hα hα2 hp0 hp1]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (stableLevyTruncatedExponent_limit α p t hα hα2 hp0 hp1 ε hε)

end ProSto.Basics
