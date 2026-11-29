import ProSto.Brownian.BrownianSourceScalarExistence
import ProSto.Brownian.KolmogorovContinuousVersions

/-! Source `bm` (1639–1649): arbitrary even Gaussian moments and
indistinguishability yield all subcritical scalar Hölder exponents on the
same already constructed Brownian model. The critical exponent exclusion,
which the source defers to its later LLI, is not claimed here. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem brownianSource_even_moment_modification (n : ℕ) (hn : 2 ≤ n) :
    ∃ Y : ℝ≥0 → PreBrownianNormalSample → ℝ,
      SourceKolmogorovModification preBrownianNormalProduct brownianSourceJuxtaposition Y
        (2*(n : ℝ)) ((n : ℝ)-1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ 2*(n : ℝ) := by linarith
  have hp0 : 0 < 2*(n : ℝ) := by linarith
  have hε : 0 < (n : ℝ)-1 := by linarith
  have hc : 0 < brownianStandardAbsMoment (2*(n : ℝ))+1 := by
    linarith [brownianStandardAbsMoment_nonneg (2*(n : ℝ))]
  apply kolcon_full_source_theorem preBrownianNormalProduct brownianSourceJuxtaposition
    (2*(n : ℝ)) ((n : ℝ)-1) (brownianStandardAbsMoment (2*(n : ℝ))+1) hp hε hc
    brownianSourceJuxtaposition_measurable
  intro s t
  obtain ⟨hint, heq⟩ := preBrownian_increment_absolute_moment brownianSourceJuxtaposition_preBrownian
    (2*(n : ℝ)) hp0 s t
  refine ⟨hint, ?_⟩
  rw [heq]
  have hpEq : 2*(n : ℝ)/2 = n := by ring
  have hεEq : 1+((n : ℝ)-1) = n := by ring
  rw [hpEq, hεEq]
  gcongr
  linarith

theorem brownian_subcritical_exponent_even_order (γ : ℝ) (hγ : γ < 1/2) :
    ∃ n : ℕ, 2 ≤ n ∧ γ < ((n : ℝ)-1)/(2*(n : ℝ)) := by
  let δ : ℝ := 1/2-γ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (1/(2*δ)))
  have hn2R : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R.le
  refine ⟨n, hn2, ?_⟩
  have hrec : 1/(2*δ) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hmul : (1 : ℝ) < (n : ℝ)*(2*δ) := (div_lt_iff₀ (by positivity)).mp hrec
  apply (lt_div_iff₀ (by linarith : 0 < 2*(n : ℝ))).mpr
  dsimp [δ] at hmul
  nlinarith

/-- Every higher-moment continuous version is the same actual Brownian path
almost surely, using the printed countable-dense-time argument. -/
theorem brownianSourceScalarModel_higher_version
    (n : ℕ) (_hn : 2 ≤ n)
    (Y : ℝ≥0 → PreBrownianNormalSample → ℝ)
    (hY : SourceKolmogorovModification preBrownianNormalProduct brownianSourceJuxtaposition Y
      (2*(n : ℝ)) ((n : ℝ)-1)) :
    ∀ᵐ ω ∂preBrownianNormalProduct, ∀ t, brownianSourceScalarModel t ω = Y t ω :=
  kolcon_continuous_versions_indistinguishable preBrownianNormalProduct brownianSourceScalarModel Y
    (Filter.Eventually.of_forall brownianSourceScalarModel_modification.continuous)
    (Filter.Eventually.of_forall hY.continuous)
    (fun t => (brownianSourceScalarModel_modification.ae_eq t).trans (hY.ae_eq t).symm)

theorem brownianSourceScalarModel_all_subcritical_holder :
    ∀ᵐ ω ∂preBrownianNormalProduct, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω) ≤ C*edist s t^γ := by
  have hnAE (n : ℕ) : ∀ᵐ ω ∂preBrownianNormalProduct, 2 ≤ n →
      ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ((n : ℝ)-1)/(2*(n : ℝ)) →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω) ≤ C*edist s t^γ := by
    by_cases hn : 2 ≤ n
    · obtain ⟨Y, hY⟩ := brownianSource_even_moment_modification n hn
      filter_upwards [brownianSourceScalarModel_higher_version n hn Y hY, hY.holder_paths] with ω heq hω
      intro _ T γ hγ hγlt
      obtain ⟨C, hC⟩ := hω T γ hγ hγlt
      exact ⟨C, fun s t hs ht => by simpa only [heq] using hC s t hs ht⟩
    · exact Filter.Eventually.of_forall (fun ω h => (hn h).elim)
  filter_upwards [ae_all_iff.mpr hnAE] with ω hω
  intro T γ hγ hγlt
  obtain ⟨n, hn, hcap⟩ := brownian_subcritical_exponent_even_order γ hγlt
  exact hω n hn T γ hγ hcap

/-- The source's random Hölder constant is measurable for every subcritical
exponent and finite horizon, on the actual constructed Brownian model. -/
theorem brownianSourceScalarModel_random_holder_constant
    (T : ℝ≥0) (γ : ℝ) (hγ : 0 < γ) (hγlt : γ < 1/2) :
    ∃ C : PreBrownianNormalSample → ℝ≥0, Measurable C ∧ ∀ᵐ ω ∂preBrownianNormalProduct,
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω) ≤ C ω*edist s t^γ := by
  obtain ⟨n, hn, hcap⟩ := brownian_subcritical_exponent_even_order γ hγlt
  obtain ⟨Y, hY⟩ := brownianSource_even_moment_modification n hn
  obtain ⟨C, hCm, hC⟩ := hY.random_holder_constant T γ hγ hcap
  refine ⟨C, hCm, ?_⟩
  filter_upwards [brownianSourceScalarModel_higher_version n hn Y hY, hC] with ω heq hω
  exact fun s t hs ht => by simpa only [heq] using hω s t hs ht

end ProSto.Brownian
