import ProSto.Basics.StableLevyTruncatedProbabilityApproximation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Existence of the actual asymmetric exponent law, derived from the
finite jump probability approximations. This is not yet a stable-domain
CLT or a path-space result. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyExponentLaw_exists (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (ν : Measure ℝ) t = Complex.exp (stableLevyCharacteristicExponent α p t) := by
  let ε : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let μ : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨stableLevyTruncatedProbabilityApproximation α p (ε n),
      stableLevyTruncatedProbabilityApproximation_probability α p (ε n) hα hp0 hp1 (he n)⟩
  have hε : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hc (t : ℝ) : Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop
      (𝓝 (Complex.exp (stableLevyCharacteristicExponent α p t))) := by
    have hh := Complex.continuous_exp.continuousAt.tendsto.comp
      (stableLevyTruncatedExponent_limit α p t hα hα2 hp0 hp1 ε hε)
    change Tendsto (fun n => charFun (stableLevyTruncatedProbabilityApproximation α p (ε n)) t)
      atTop _
    simp_rw [stableLevyTruncatedProbabilityApproximation_characteristic α p _ t
      hα hp0 hp1 (he _)]
    exact hh
  have hcont : ContinuousAt (fun t => Complex.exp (stableLevyCharacteristicExponent α p t)) 0 := by
    apply Complex.continuous_exp.continuousAt.comp
    simpa only [ContinuousAt,stableLevyCharacteristicExponent_zero] using
      stableLevyCharacteristicExponent_tendsto_zero α p hα hα2 hp0 hp1
  have ht := isTightMeasureSet_of_tendsto_charFun hcont hc
  have hset : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μ} =
      Set.range (fun n => (μ n : Measure ℝ)) := by
    ext ν
    constructor
    · rintro ⟨Q,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,⟨n,rfl⟩,rfl⟩
  have hk : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (hset.symm ▸ ht)
  obtain ⟨ν,_,φ,hφ,hlim⟩ := hk.tendsto_subseq
    (fun n => subset_closure (show μ n ∈ Set.range μ from ⟨n,rfl⟩))
  refine ⟨ν,fun t => ?_⟩
  have h₁ := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim) t
  have h₂ := (hc t).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h₁ h₂

end ProSto.Basics
