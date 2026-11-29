import ProSto.Brownian.WienerIntegralFullSourceTheorem
import ProSto.Brownian.SourceShiftedLILHolderCorollary

/-! Gaussian finite increment sums, the deterministic L² extension, and the
distinction between this stochastic pairing and a pathwise Hilbert pairing. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ)

theorem source_wiener_arbitrary_increment_sum_law
    (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) {ι : Type*} (F : Finset ι)
    (a : ι → ℝ) (s t : ι → ℝ≥0) (hst : ∀ i ∈ F, s i ≤ t i) :
    HasLaw (fun ω => ∑ i ∈ F, a i * (B (t i) ω - B (s i) ω))
      (gaussianReal 0 (‖∑ i ∈ F, a i • sourceWienerInterval (s i) (t i)‖₊^2)) P := by
  let C := fun t ω => B t ω - B 0 ω
  have hC : IsBrownianReal C P := lli_center_isBrownian hi hl hc
  apply (sourceWienerVariable_law P C hC _).congr
  have he := (sourceWienerIntegral_actual_step_formula P C hC F a s t hst).symm
  simpa [C, sub_sub_sub_cancel_right, sourceWienerVariable] using he

omit [IsProbabilityMeasure P] in
/-- Any deterministic L² function has the stated centered Gaussian integral,
obtained as the L² limit for every approximating sequence of step sums. -/
theorem source_wiener_gaussian_extension (hB : IsBrownianReal B P) (f : SourceWienerHilbert) :
    HasLaw (sourceWienerVariable P B hB f) (gaussianReal 0 (‖f‖₊^2)) P ∧
    (∃ a : ℕ → SourceWienerStepCoefficients,
      Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f)) ∧
    (∀ a : ℕ → SourceWienerStepCoefficients,
      Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f) →
      Tendsto (fun n => sourceWienerStepIntegralRaw P B hB (a n)) atTop
        (𝓝 (sourceWienerIntegral P B hB f))) :=
  ⟨sourceWienerVariable_law P B hB f, sourceWienerStep_approximation_exists f,
    sourceWienerIntegral_tendsto_of_step_approximation P B hB f⟩

private lemma interval_norm {s t : ℝ≥0} (hst : s ≤ t) :
    ‖sourceWienerInterval s t‖ = Real.sqrt ((t : ℝ) - s) := by
  rw [norm_eq_sqrt_real_inner, sourceWienerInterval_eq_time_sub hst, inner_sub_left,
    inner_sub_right, inner_sub_right]
  simp only [sourceWienerTimeVector_inner, min_self, min_eq_right (show (s:ℝ) ≤ t from hst),
    min_eq_left (show (s:ℝ) ≤ t from hst)]
  congr 1
  ring

/-- Almost surely no vector of deterministic-time L² can represent the
Brownian increment functional by pathwise inner products, even on the unit
interval. A vector doing so would force a half-Hölder bound by Cauchy–Schwarz. -/
theorem source_wiener_no_pathwise_hilbert_pairing
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ¬∃ v : SourceWienerHilbert, ∀ s t : ℝ≥0, s ≤ t → t ≤ 1 →
      inner ℝ (sourceWienerClosedInterval s t) v = B t ω - B s ω := by
  filter_upwards [source_no_half_holder_all_intervals P B hm hi hl hc] with ω hw
  rintro ⟨v,hv⟩
  apply hw (Icc 0 1) ordConnected_Icc ⟨0, by simp, 1, by simp, zero_lt_one⟩
  have hbound (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ 1) :
      |B t ω-B s ω| ≤ (‖v‖+1) * Real.sqrt |(t:ℝ)-(s:ℝ)| := by
    rw [← hv s t hst ht, sourceWienerClosedInterval_eq, abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]
    have h := abs_real_inner_le_norm (sourceWienerInterval s t) v
    rw [interval_norm hst, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨‖v‖+1, by positivity, ?_⟩
  intro s hs t ht
  rcases le_total s t with h | h
  · exact hbound s t h ht.2
  · simpa only [abs_sub_comm] using hbound t s h hs.2

end ProSto.Brownian
