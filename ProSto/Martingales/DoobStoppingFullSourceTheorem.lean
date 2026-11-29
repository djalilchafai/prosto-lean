import ProSto.Martingales.DoobStoppingSourceBounded

/-!
# Complete source stopping theorem: all alternatives and three process classes

Source: `ch-martingales.tex:doobstopping`, all of (i) and (ii)(a)–(c),
including the final submartingale/supermartingale sentence. No conditional
oscillation sign, finite-valued stopping map, domination or terminal law is
added as an input. Each of the three process-class antecedents is independent.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

/-- Exactly the three sufficient stopping alternatives printed in the source. -/
def SourceDoobStoppingAlternative
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) : Prop :=
  (∃ N : ℕ, ∀ᵐ ω ∂μ, T ω ≤ (N : WithTop ℕ)) ∨
  ((∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧ UniformIntegrable (stoppedProcess X T) 1 μ) ∨
  (∃ C : ℝ, (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) < ⊤ ∧
    ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ] fun _ => C)

/-- The source limit proof discharges every alternative without assuming
any terminal integrability, limiting expectation or majorant contract. -/
theorem source_stopping_all_alternatives_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (ha : SourceDoobStoppingAlternative μ ℱ X T) :
    Integrable (stoppedValue X T) μ ∧
    Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X T ω ∂μ)) := by
  rcases ha with ⟨N, hb⟩ | ⟨hf, hui⟩ | ⟨C, hmean, hosc⟩
  · exact source_stopping_bounded_limit μ ℱ X hi T hT N hb
  · have h := source_stopping_uniformIntegrable_limit μ X T hf hui
    exact ⟨h.1, h.2.2⟩
  · have hC : 0 ≤ max C 0 := le_max_right _ _
    have hosc' : ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ]
        fun _ => max C 0 := by
      intro n
      filter_upwards [hosc n] with ω hω
      exact hω.trans (le_max_left C 0)
    obtain ⟨hD, hb⟩ := sourceStoppingVariation_integrable_dominator μ ℱ X hi hm T hT
      (max C 0) hC hosc' hmean
    exact source_stopping_dominated_limit μ X T
      (source_stoppingTime_ae_finite_of_finite_mean μ ℱ T hT hmean)
      (fun n => (integrable_stoppedProcess hT hi n).aestronglyMeasurable)
      (fun ω => (sourceStoppingVariation X T ω).toReal) hD hb

/-- Finite-horizon and terminal expectation conclusions, with their relation
oriented as E(X_stopped) relation E(X0). -/
def SourceDoobStoppedExpectations
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (r : ℝ → ℝ → Prop) : Prop :=
  (∀ n, Integrable (stoppedProcess X T n) μ ∧
    r (∫ ω, stoppedProcess X T n ω ∂μ) (∫ ω, X 0 ω ∂μ)) ∧
  (SourceDoobStoppingAlternative μ ℱ X T → Integrable (stoppedValue X T) μ ∧
    r (∫ ω, stoppedValue X T ω ∂μ) (∫ ω, X 0 ω ∂μ))

/-- All original Doob stopping clauses, for the actual possibly infinite time. -/
theorem doobStopping_full_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    (Martingale X ℱ μ → Martingale (stoppedProcess X T) ℱ μ ∧
      SourceDoobStoppedExpectations μ ℱ X T Eq) ∧
    (Submartingale X ℱ μ → Submartingale (stoppedProcess X T) ℱ μ ∧
      SourceDoobStoppedExpectations μ ℱ X T (fun u v => v ≤ u)) ∧
    (Supermartingale X ℱ μ → Supermartingale (stoppedProcess X T) ℱ μ ∧
      SourceDoobStoppedExpectations μ ℱ X T (· ≤ ·)) := by
  have hzero : stoppedProcess X T 0 = X 0 := by
    funext ω
    exact stoppedProcess_eq_of_le (by simp)
  have hc := doobStopping_source_stopped_process μ ℱ X T hT
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have hy := hc.1 hx
    refine ⟨hy, ?_, ?_⟩
    · intro n
      refine ⟨hy.integrable n, ?_⟩
      have he := hy.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
      simpa only [setIntegral_univ, hzero] using he.symm
    · intro ha
      obtain ⟨hi, hl⟩ := source_stopping_all_alternatives_limit μ ℱ X hx.integrable
        (fun n => ((hx.stronglyMeasurable n).mono (ℱ.le n)).measurable) T hT ha
      exact ⟨hi, (source_stopping_expectations_of_integral_limit μ ℱ X T hT hl).1 hx⟩
  · intro hx
    have hy := hc.2.1 hx
    refine ⟨hy, ?_, ?_⟩
    · intro n
      refine ⟨hy.integrable n, ?_⟩
      simpa only [setIntegral_univ, hzero] using
        hy.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    · intro ha
      obtain ⟨hi, hl⟩ := source_stopping_all_alternatives_limit μ ℱ X hx.integrable
        (fun n => ((hx.stronglyMeasurable n).mono (ℱ.le n)).measurable) T hT ha
      exact ⟨hi, (source_stopping_expectations_of_integral_limit μ ℱ X T hT hl).2.1 hx⟩
  · intro hx
    have hy := hc.2.2 hx
    refine ⟨hy, ?_, ?_⟩
    · intro n
      refine ⟨hy.integrable n, ?_⟩
      simpa only [setIntegral_univ, hzero] using
        hy.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    · intro ha
      obtain ⟨hi, hl⟩ := source_stopping_all_alternatives_limit μ ℱ X hx.integrable
        (fun n => ((hx.stronglyMeasurable n).mono (ℱ.le n)).measurable) T hT ha
      exact ⟨hi, (source_stopping_expectations_of_integral_limit μ ℱ X T hT hl).2.2 hx⟩

end ProSto.Martingales
