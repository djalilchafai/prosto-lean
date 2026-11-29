import ProSto.Conditioning.GaltonWatsonHistoryEventTests
import Mathlib.Probability.Martingale.Basic

/-! The normalized Galton--Watson population is a martingale in its natural
population-history filtration when the offspring mean is strictly positive
and finite. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

noncomputable def galtonWatsonOffspringMean (μ : Measure ℕ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂μ

noncomputable def galtonWatsonPopulationHistoryFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) where
  seq := galtonWatsonHistorySigma
  mono' := by
    intro n j hnj
    unfold galtonWatsonHistorySigma
    apply iSup_le
    intro k
    apply iSup_le
    intro hk
    exact le_iSup_of_le k <| le_iSup_of_le
      (Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hk) hnj)) le_rfl
  le' := by
    intro n
    unfold galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le

noncomputable def galtonWatsonNormalizedPopulation
    (μ : Measure ℕ) (n : ℕ) (ω : GaltonWatsonOffspringArray) : ℝ :=
  (galtonWatsonPopulation n ω : ℝ) /
    (galtonWatsonOffspringMean μ) ^ n

theorem galtonWatson_normalized_population_isMartingale
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hm_pos : 0 < galtonWatsonOffspringMean μ) :
    Martingale (galtonWatsonNormalizedPopulation μ)
      galtonWatsonPopulationHistoryFiltration
      (galtonWatsonOffspringArrayLaw μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let ℱ := galtonWatsonPopulationHistoryFiltration
  let m := galtonWatsonOffspringMean μ
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hZint (n : ℕ) : Integrable
      (fun ω : GaltonWatsonOffspringArray =>
        (galtonWatsonPopulation n ω : ℝ)) P := by
    exact galtonWatson_population_integrable μ hμ n
  have hMInt (n : ℕ) : Integrable (galtonWatsonNormalizedPopulation μ n) P := by
    have h := (hZint n).div_const (m ^ n)
    convert h using 1 <;> ext ω <;> simp [galtonWatsonNormalizedPopulation, m,
      div_eq_mul_inv, smul_eq_mul]
  have hZhist (n : ℕ) :
      Measurable[galtonWatsonHistorySigma n] (galtonWatsonPopulation n) := by
    apply measurable_iff_comap_le.mpr
    unfold galtonWatsonHistorySigma
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hMadapt : StronglyAdapted ℱ (galtonWatsonNormalizedPopulation μ) := by
    intro n
    have hnormMeas : Measurable[galtonWatsonHistorySigma n]
        (galtonWatsonNormalizedPopulation μ n) := by
      change Measurable[galtonWatsonHistorySigma n]
        (fun ω => (galtonWatsonPopulation n ω : ℝ) /
          (galtonWatsonOffspringMean μ) ^ n)
      exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (hZhist n)).div_const _
    exact hnormMeas.stronglyMeasurable
  have hstep (n : ℕ) :
      P[galtonWatsonNormalizedPopulation μ (n + 1) |
        galtonWatsonHistorySigma n] =ᵐ[P]
        galtonWatsonNormalizedPopulation μ n := by
    have hscale := condExp_smul (μ := P) (m₀ := MeasurableSpace.pi)
      ((m ^ (n + 1))⁻¹ : ℝ)
      (fun ω : GaltonWatsonOffspringArray =>
        (galtonWatsonPopulation (n + 1) ω : ℝ)) (galtonWatsonHistorySigma n)
    have hraw := galtonWatson_next_population_condExp_history_ae μ hμ n
    have hinput : galtonWatsonNormalizedPopulation μ (n + 1) =ᵐ[P]
        (m ^ (n + 1))⁻¹ •
          (fun ω : GaltonWatsonOffspringArray =>
            (galtonWatsonPopulation (n + 1) ω : ℝ)) := by
      filter_upwards [] with ω
      simp [galtonWatsonNormalizedPopulation, galtonWatsonOffspringMean, m,
        div_eq_mul_inv, smul_eq_mul]
      ring
    have hcongr := condExp_congr_ae
      (m := galtonWatsonHistorySigma n) (m₀ := MeasurableSpace.pi) hinput
    have hscaled :
        P[galtonWatsonNormalizedPopulation μ (n + 1) |
          galtonWatsonHistorySigma n] =ᵐ[P]
          fun ω => (m ^ (n + 1))⁻¹ *
            (P[(fun ω => (galtonWatsonPopulation (n + 1) ω : ℝ)) |
              galtonWatsonHistorySigma n] ω) := by
      have h := hcongr.trans hscale
      filter_upwards [h] with ω hω
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hscaled, hraw] with ω hscaled hraw
    rw [hraw] at hscaled
    have hpow : m ^ (n + 1) = m ^ n * m := by rw [pow_succ]
    have htarget : (m ^ (n + 1))⁻¹ *
        (m * (galtonWatsonPopulation n ω : ℝ)) =
      (galtonWatsonPopulation n ω : ℝ) / m ^ n := by
      rw [hpow]
      field_simp [hm_ne]
    calc
      P[galtonWatsonNormalizedPopulation μ (n + 1) |
          galtonWatsonHistorySigma n] ω =
          (m ^ (n + 1))⁻¹ *
            (m * (galtonWatsonPopulation n ω : ℝ)) := hscaled
      _ = galtonWatsonNormalizedPopulation μ n ω := by
        simpa [galtonWatsonNormalizedPopulation, galtonWatsonOffspringMean, m,
          div_eq_mul_inv] using htarget
  refine ⟨hMadapt, ?_⟩
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      have hce := condExp_of_stronglyMeasurable (ℱ.le' 0) (hMadapt 0) (hMInt 0)
      exact Filter.Eventually.of_forall fun ω => congrFun hce ω
  | succ j ih =>
      by_cases hEq : i = j + 1
      · subst i
        have hce := condExp_of_stronglyMeasurable (ℱ.le' (j + 1))
          (hMadapt (j + 1)) (hMInt (j + 1))
        exact Filter.Eventually.of_forall fun ω => congrFun hce ω
      · have hij' : i ≤ j := by omega
        have htower := condExp_condExp_of_le (μ := P)
          (f := galtonWatsonNormalizedPopulation μ (j + 1))
          (ℱ.mono' hij') (ℱ.le' j)
        have hone := hstep j
        have hcongr := condExp_congr_ae
          (m := ℱ i) (m₀ := MeasurableSpace.pi) hone
        calc
          P[galtonWatsonNormalizedPopulation μ (j + 1) | ℱ i] =ᵐ[P]
              P[P[galtonWatsonNormalizedPopulation μ (j + 1) | ℱ j] | ℱ i] :=
                htower.symm
          _ =ᵐ[P] P[galtonWatsonNormalizedPopulation μ j | ℱ i] := hcongr
          _ =ᵐ[P] galtonWatsonNormalizedPopulation μ i := ih hij'

end ProSto.Conditioning
