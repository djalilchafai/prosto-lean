import ProSto.Basics.StableLevyCanonicalLevyProperties
import ProSto.Basics.StableLevyCanonicalNonGaussianLaw
import ProSto.Basics.StableLevyOriginalSpaceCadlagFiniteDimensional
import ProSto.Basics.StableDomainOfAttractionInfiniteSecondMoment

/-! Corrected finite-dimensional companion to ch-brownien.tex194–197.
The explicit original-law tail hypotheses give derived normalization,
actual infinite variance, and finite-dimensional limits of the actual
original iid walk to an actual measurable càdlàg non-Gaussian stable Lévy
process. This is NOT the full trajectory scaling theorem: Skorokhod path
law convergence remains a separate active obligation. The unqualified
infinite-variance/non-Gaussian reading is addressed by the separately
accepted Gaussian-boundary counterexample; the source TeX is unchanged. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_finite_dimensional_cadlag_levy_companion {Ω ι : Type*}
    [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (v : ι → ℝ≥0) (I : Finset ι) :
    let B := stableLevyCanonicalProcess α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one
    let Q := stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one
    let a := stableDomainIntegerNormalization μ
    StableDomainOfAttractionNormalization μ a ∧
    ((∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂μ) = ⊤) ∧
    (∀ t ω, stableLevyOriginalWalk X μ a 0 t ω = 0) ∧
    (∀ t, Measurable (B t)) ∧
    (B 0 =ᵐ[Q] (fun _ => 0)) ∧
    (∀ z, IsCadlag (fun t => B t z)) ∧
    (∀ (k : ℕ) (w : Fin (k+1) → ℝ≥0), Monotone w →
      iIndepFun (fun j : Fin k => fun z => B (w j.succ) z-B (w j.castSucc) z) Q) ∧
    (∀ s t : ℝ≥0, s ≤ t → HasLaw (fun z => B t z-B s z)
      (stableLevyProcessMarginal α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one (t-s)) Q) ∧
    (∀ (w : ℕ → ℝ≥0) (t : ℝ≥0), Tendsto w atTop (𝓝 t) →
      TendstoInMeasure Q (fun n => B (w n)) atTop (B t)) ∧
    (∀ (m : ℝ) (σ : ℝ≥0), Q.map (B 1) ≠ gaussianReal m σ) ∧
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : I => stableLevyOriginalWalk X μ a n (v j.val) ω))
      atTop (fun z : ℕ → ℝ => toLp 2 (fun j : I => B (v j.val) z)) (fun _ => P) Q := by
  obtain ⟨hBm,hB0,hBc,hBi,hBl,hBs⟩ := stableLevy_canonical_cadlag_levy_process α p h.alpha_pos h.alpha_lt_two
    h.balance_nonneg h.balance_le_one
  exact ⟨stableDomain_normalization_from_tails μ h,stableDomain_infinite_second_moment μ h,
    fun t ω => stableLevyOriginalWalk_zero_row X μ _ t ω,hBm,hB0,hBc,hBi,hBl,hBs,
    fun m σ => stableLevyCanonicalProcess_time_one_not_gaussian α p h.alpha_pos h.alpha_lt_two
      h.balance_nonneg h.balance_le_one m σ,
    stableDomain_original_space_cadlag_levy_fdd P X hm μ hi hl h v I⟩

end ProSto.Basics
