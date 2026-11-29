import ProSto.Markov.SourceGaltonWatsonExtinction
import ProSto.Markov.SourceGaltonWatsonPGFSecondDerivative

/-! Source endpoint for the subsection "Probabilité d'extinction" of the
Galton–Watson example in `ch-markov.tex`: assembled statement for every source
Galton–Watson model with reproduction law `P = μ` under the standing
hypotheses `Z_0 = 1`, `0 < p₀ ≤ p₀ + p₁ < 1` and finite mean `m`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning

noncomputable section
namespace ProSto.Markov

local notation "Row" => ℕ → ℕ

/-- Extinction probability `ρ = P(T < ∞)` of the Galton–Watson process. -/
theorem source_galtonWatson_extinction_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {V : ℕ → Ω → Row} (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp0 : 0 < μ.real {0})
    (hp01 : μ.real {0} + μ.real {1} < 1) :
    let ρ := P.real {ω | gwExtinctionTime V ω < ⊤}
    let g := gwPGF μ
    let m := galtonWatsonOffspringMean μ
    -- `{T<∞} = {Z_n → 0} = ⋃ {Z_n = 0}`, increasing union
    ({ω | gwExtinctionTime V ω < ⊤} =
        {ω | Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0)}) ∧
    ({ω | gwExtinctionTime V ω < ⊤} = ⋃ n, {ω | gwGeneration V n ω = 0}) ∧
    Monotone (fun n => {ω | gwGeneration V n ω = 0}) ∧
    -- `P(T<∞) = lim P(Z_n = 0)`, `P(Z_n = 0) = g_n(0) = g^{∘n}(0)`
    Tendsto (fun n => P.real {ω | gwGeneration V n ω = 0}) atTop (𝓝 ρ) ∧
    (∀ n, P.real {ω | gwGeneration V n ω = 0} = g^[n] 0) ∧
    Tendsto (fun n => g^[n] 0) atTop (𝓝 ρ) ∧
    -- `ρ` is a fixed point of the continuous `g : [0,1] → [0,1]`
    ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧ g ρ = ρ ∧
    -- convexity, `g''`, strict convexity, `g(0) = p₀ ∈ (0,1)`, `g(1) = 1`, `g'(1^-) = m`
    ConvexOn ℝ (Icc 0 1) g ∧
    (∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt (deriv g)
        (∑' z : ℕ, ((z : ℝ) + 2) * ((z : ℝ) + 1) * s ^ z * μ.real {z + 2}) s ∧
      0 ≤ ∑' z : ℕ, ((z : ℝ) + 2) * ((z : ℝ) + 1) * s ^ z * μ.real {z + 2}) ∧
    StrictConvexOn ℝ (Icc 0 1) g ∧
    g 0 = μ.real {0} ∧ μ.real {0} ∈ Ioo (0 : ℝ) 1 ∧ g 1 = 1 ∧
    HasDerivWithinAt g m (Iic 1) 1 ∧
    -- case `m ≤ 1`
    (m ≤ 1 → (∀ s ∈ Ico (0 : ℝ) 1, s < g s) ∧ (∀ s ∈ Icc (0 : ℝ) 1, g s = s ↔ s = 1) ∧
      ρ = 1) ∧
    -- case `m > 1`
    (1 < m → ∃ s₀ ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) 1, g s = s ↔ s = s₀ ∨ s = 1) ∧
      (∀ s ∈ Ico (0 : ℝ) s₀, s < g s) ∧ (∀ s ∈ Ioo s₀ 1, g s < s) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => g^[n] s) atTop (𝓝 s₀) ∧
        ¬ Tendsto (fun n => g^[n] s) atTop (𝓝 1)) ∧
      ρ = s₀) := by
  intro ρ g m
  obtain ⟨hE1, hE2, hE3⟩ := gw_extinction_events V
  obtain ⟨h1, h2, h3, -⟩ := hM.extinction_probability
  have hp0lt : μ.real {0} < 1 := by
    have : 0 ≤ μ.real {1} := measureReal_nonneg
    linarith
  refine ⟨hE1, hE2, hE3, h1, hM.prob_generation_zero, h2, gwPGF_continuousOn μ,
    fun s hs => gwPGF_mem μ hs, h3, gwPGF_convexOn,
    fun s hs => (gwPGF_second_derivative μ hs).2, gwPGF_strictConvexOn hp01, gwPGF_zero μ,
    ⟨hp0, hp0lt⟩, gwPGF_one μ, gwPGF_hasDerivWithinAt_one hμ, fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨hfix, hρ, -⟩ := hM.extinction_of_mean_le_one hμ hp01 hm
    exact ⟨fun s hs => gwPGF_gt_self_of_mean_le_one hμ hp01 hm hs.1 hs.2, hfix, hρ⟩
  · obtain ⟨s₀, hs₀, hfix, huniq, hbelow, habove⟩ :=
      gwPGF_supercritical_fixed_point hμ hp0 hp01 hm
    obtain ⟨s₁, hs₁, hfix₁, hρ⟩ := hM.extinction_of_mean_gt_one hμ hp0 hp01 hm
    have h01 : s₁ = s₀ := huniq s₁ ⟨hs₁.1.le, hs₁.2⟩ ((hfix₁ s₁ ⟨hs₁.1.le, hs₁.2.le⟩).2
      (Or.inl rfl))
    subst h01
    exact ⟨s₁, hs₁, hfix₁, hbelow, habove,
      gwPGF_supercritical_iterates hμ hp0 hp01 hm hs₁ hfix, hρ⟩

end ProSto.Markov
