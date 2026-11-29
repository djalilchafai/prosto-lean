import ProSto.Poisson.SourceCtmcConstruction

/-! Repair for `ch-poisson.tex` lines 1448–1449 («Cette variable est définie pour
tout réel `t ≥ 0` ssi il n'y a pas explosion p.s.: `P(T_∞ = ∞) = 1`»), in the
construction model of `SourceCtmcConstruction`.

"`X_t = Z_{N_t}` is defined" is encoded non-tautologically as: the bracket
`T_n ≤ t < T_{n+1}` defining `N_t` exists (and is then unique). We prove, without
any non-explosion assumption, that almost surely, for every `t ≥ 0`, such a
bracket exists iff `t < T_∞` (and is unique when it exists); hence
(a.s. every `t ≥ 0` has a unique bracket) ⇔ `P(T_∞ = ∞) = 1`, and the fixed-time
version (a.s. a unique bracket at `t`) ⇔ `P(t < T_∞) = 1`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
  [MeasurableSingletonClass E]

/-- Almost surely, for every `t ≥ 0`: a bracket `T_n ≤ t < T_{n+1}` exists iff
`t < T_∞`, and it is unique whenever it exists (no non-explosion assumption). -/
theorem source_ctmc_bracket_exists_iff_lt_explosion (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      ((∃ n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
        ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω) ∧
      ((∃ n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) →
        ∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) := by
  filter_upwards [source_ctmc_jump_times_strictMono_unique_count P Z A rate hr hlaw,
    sourceCtmc_selected_waits_pos P Z A rate hr hlaw] with ω hω hpos
  obtain ⟨-, -, hcount⟩ := hω
  intro t ht
  have hiff : (∃ n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
      ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω := by
    constructor
    · rintro ⟨n, -, h2⟩
      calc ENNReal.ofReal t < ENNReal.ofReal (sourceCtmcJumpTime Z A (n + 1) ω) :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht h2)).mpr h2
        _ ≤ sourceCtmcExplosionTime Z A ω :=
            sourceCtmc_jumpTime_le_explosion Z A ω (fun k => (hpos k).le) (n + 1)
    · intro hlt
      exact (hcount t ht hlt).1.exists
  exact ⟨hiff, fun h => (hcount t ht (hiff.mp h)).1⟩

/-- Lines 1448–1449 (repaired): almost surely every `t ≥ 0` has a unique bracket
`T_n ≤ t < T_{n+1}` (so `N_t` and `X_t = Z_{N_t}` are genuinely defined for all
`t ≥ 0`) iff there is almost surely no explosion, `P(T_∞ = ∞) = 1`. -/
theorem source_ctmc_defined_everywhere_iff_nonexplosion_bracket
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        ∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
      P {ω | sourceCtmcExplosionTime Z A ω = ∞} = 1 := by
  have hpt : ∀ᵐ ω ∂P, (∀ t : ℝ, 0 ≤ t →
        ∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
      sourceCtmcExplosionTime Z A ω = ∞ := by
    filter_upwards [source_ctmc_bracket_exists_iff_lt_explosion P Z A rate hr hlaw] with ω hω
    constructor
    · intro h
      by_contra hne
      set T := sourceCtmcExplosionTime Z A ω
      have h1 := (hω T.toReal ENNReal.toReal_nonneg).1.mp (h T.toReal ENNReal.toReal_nonneg).exists
      rw [ENNReal.ofReal_toReal hne] at h1
      exact lt_irrefl _ h1
    · intro h t ht
      have hlt : ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω := by
        rw [h]; exact ENNReal.ofReal_lt_top
      exact (hω t ht).2 ((hω t ht).1.mpr hlt)
  rw [Filter.eventually_congr hpt]
  have hm := (source_ctmc_explosion_time_measurable Z hZ A hA).1
  rw [ae_iff_measure_eq (p := fun ω => sourceCtmcExplosionTime Z A ω = ∞)
    (hm (measurableSet_singleton ∞)).nullMeasurableSet, measure_univ]

/-- Fixed-time version: for `t ≥ 0`, almost surely a unique bracket exists at `t`
(`X_t` is a.s. defined) iff `P(t < T_∞) = 1`. -/
theorem source_ctmc_defined_at_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (t : ℝ) (ht : 0 ≤ t) :
    (∀ᵐ ω ∂P,
        ∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
      P {ω | ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω} = 1 := by
  have hpt : ∀ᵐ ω ∂P,
      (∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ↔
        ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω := by
    filter_upwards [source_ctmc_bracket_exists_iff_lt_explosion P Z A rate hr hlaw] with ω hω
    exact ⟨fun h => (hω t ht).1.mp h.exists, fun h => (hω t ht).2 ((hω t ht).1.mpr h)⟩
  rw [Filter.eventually_congr hpt]
  have hm := (source_ctmc_explosion_time_measurable Z hZ A hA).1
  rw [ae_iff_measure_eq (p := fun ω => ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω)
    (measurableSet_lt measurable_const hm).nullMeasurableSet, measure_univ]

end ProSto.Poisson
end
