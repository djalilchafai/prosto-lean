import ProSto.Martingales.SourceStoppingSigmaAlgebraLemma

/-!
# Footnote to line 1233: the events `{T = k}` for an a.s. constant time

Source: `ch-martingales.tex:1234–1239`. General fact: if `T = n` almost
surely then `P(T = n) = 1` and `P(T = k) = 0` for `k ≠ n`. Example (same
three-point space and filtration as `footnoteFiltration`, `P = δ₀`): the time
`T = 0, 1, 2` on `0, 1, 2` is a stopping time with `T = 0` a.s., yet
`{T = 1}` and `{T = 2}` are null, nonempty and not in `ℱ₀`; `{T = 0}` has
probability one but is not `Ω`; and `ℱ_T ≠ ℱ₀`.
-/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Martingales

/-- Lines 1234–1236, general opening implication. -/
theorem source_ae_constant_time_probabilities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → WithTop ℕ) (n : ℕ)
    (h : ∀ᵐ ω ∂P, T ω = n) :
    P {ω | T ω = n} = 1 ∧ ∀ k : WithTop ℕ, k ≠ n → P {ω | T ω = k} = 0 := by
  refine ⟨?_, fun k hk => ?_⟩
  · have hc : P {ω | T ω = n}ᶜ = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp h)
      exact hω
    rw [measure_congr (ae_eq_univ.mpr hc), measure_univ]
  · exact measure_mono_null (fun ω (hω : ω ∈ {ω | T ω = k}) =>
        show ω ∈ {a | ¬ T a = n} from fun hn => hk ((mem_ofPred_eq ▸ hω).symm.trans hn))
      (ae_iff.mp h)

/-- The time `0, 1, 2` on the points `0, 1, 2`. -/
def footnoteTime3 (ω : FootnoteOmega) : WithTop ℕ := (ω.val : ℕ)

theorem footnoteTime3_isStoppingTime : IsStoppingTime footnoteFiltration footnoteTime3 := by
  intro n
  by_cases hn : n = 0
  · subst hn
    change MeasurableSet[MeasurableSpace.comap (fun ω : FootnoteOmega => decide (ω = 0)) ⊤] _
    refine ⟨{true}, trivial, ?_⟩
    ext ω; fin_cases ω <;> simp [footnoteTime3]
  · change MeasurableSet[if n = 0 then
      MeasurableSpace.comap (fun ω : FootnoteOmega => decide (ω = 0)) ⊤ else ⊤] _
    rw [ite_eq_right hn]; trivial

theorem footnote_not_measurable_zero (s : Set FootnoteOmega) (h1 : (1 : FootnoteOmega) ∈ s)
    (h2 : (2 : FootnoteOmega) ∉ s) : ¬ MeasurableSet[footnoteFiltration 0] s := by
  change ¬ MeasurableSet[if (0 : ℕ) = 0 then
    MeasurableSpace.comap (fun ω : FootnoteOmega => decide (ω = 0)) ⊤ else ⊤] _
  rw [ite_eq_left rfl]
  rintro ⟨t, _, ht⟩
  have h1' : (1 : FootnoteOmega) ∈ (fun ω : FootnoteOmega => decide (ω = 0)) ⁻¹' t := by
    rw [ht]; exact h1
  have h2' : (2 : FootnoteOmega) ∈ (fun ω : FootnoteOmega => decide (ω = 0)) ⁻¹' t := by
    simpa using h1'
  rw [ht] at h2'
  exact h2 h2'

/-- Lines 1234–1239: an a.s. constant stopping time whose level sets
`{T = k}`, `k ≠ 0`, are not in `ℱ₀`, with `ℱ_T ≠ ℱ₀`. -/
theorem source_ae_constant_time_events_not_in_filtration :
    let P : Measure FootnoteOmega := Measure.dirac 0
    (∀ᵐ ω ∂P, footnoteTime3 ω = (0 : ℕ)) ∧
    P {ω | footnoteTime3 ω = (0 : ℕ)} = 1 ∧ {ω | footnoteTime3 ω = (0 : ℕ)} ≠ univ ∧
    (∀ k : ℕ, k ≠ 0 → P {ω | footnoteTime3 ω = k} = 0) ∧
    {ω | footnoteTime3 ω = (1 : ℕ)} ≠ ∅ ∧ {ω | footnoteTime3 ω = (2 : ℕ)} ≠ ∅ ∧
    ¬ MeasurableSet[footnoteFiltration 0] {ω | footnoteTime3 ω = (1 : ℕ)} ∧
    ¬ MeasurableSet[footnoteFiltration 0] {ω | footnoteTime3 ω = (2 : ℕ)} ∧
    footnoteTime3_isStoppingTime.measurableSpace ≠ footnoteFiltration 0 := by
  intro P
  have hae : ∀ᵐ ω ∂P, footnoteTime3 ω = (0 : ℕ) :=
    (ae_dirac_iff MeasurableSet.of_discrete).mpr (by simp [footnoteTime3])
  have hgen := source_ae_constant_time_probabilities P footnoteTime3 0 hae
  have h1 : ¬ MeasurableSet[footnoteFiltration 0] {ω | footnoteTime3 ω = (1 : ℕ)} :=
    footnote_not_measurable_zero _ (by simp [footnoteTime3]) (by simp [footnoteTime3])
  refine ⟨hae, hgen.1, ?_, fun k hk => hgen.2 k (by exact_mod_cast hk), ?_, ?_, h1, ?_, ?_⟩
  · intro h
    have : (1 : FootnoteOmega) ∈ {ω | footnoteTime3 ω = (0 : ℕ)} := h ▸ mem_univ _
    simp [footnoteTime3] at this
  · exact Set.nonempty_iff_ne_empty.mp ⟨1, by simp [footnoteTime3]⟩
  · exact Set.nonempty_iff_ne_empty.mp ⟨2, by simp [footnoteTime3]⟩
  · intro h
    have : (2 : FootnoteOmega) ∈ {ω | footnoteTime3 ω = (2 : ℕ)} := by simp [footnoteTime3]
    -- a set in `ℱ₀` containing `2` contains `1`
    change MeasurableSet[if (0 : ℕ) = 0 then
      MeasurableSpace.comap (fun ω : FootnoteOmega => decide (ω = 0)) ⊤ else ⊤] _ at h
    rw [ite_eq_left rfl] at h
    obtain ⟨t, _, ht⟩ := h
    have h2' : (2 : FootnoteOmega) ∈ (fun ω : FootnoteOmega => decide (ω = 0)) ⁻¹' t := by
      rw [ht]; exact this
    have h1' : (1 : FootnoteOmega) ∈ (fun ω : FootnoteOmega => decide (ω = 0)) ⁻¹' t := by
      simpa using h2'
    rw [ht] at h1'
    simp [footnoteTime3] at h1'
  · intro h
    have hin : MeasurableSet[footnoteTime3_isStoppingTime.measurableSpace]
        {ω | footnoteTime3 ω = (1 : ℕ)} :=
      footnoteTime3_isStoppingTime.measurableSet_eq_of_countable' 1
    exact h1 (h ▸ hin)

end ProSto.Martingales
