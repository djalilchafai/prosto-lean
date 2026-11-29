import ProSto.Conditioning.SourceL2ConditionalProjection

/-!
# Source construction for arbitrary positive extended variables

Source: `ch-conditionnement.tex:329–373`. Bounded truncations X∧n are
projected in L². Projection linearity and positivity prove AE monotonicity.
The B-measurable extended supremum of their projected representatives is
the candidate. MCT on every B-event gives exactly the approximation property,
even when X and its expectation are infinite.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Conditioning

/-- The bounded real truncation of the source positive extended variable. -/
noncomputable def sourcePositiveTruncation {Ω : Type*} (X : Ω → ℝ≥0∞) (n : ℕ) : Ω → ℝ :=
  fun ω => (min (X ω) (n : ℝ≥0∞)).toReal

/-- Source truncations are square integrable on a probability space. -/
theorem sourcePositiveTruncation_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) (n : ℕ) :
    MemLp (sourcePositiveTruncation X n) 2 μ := by
  have hMeas : Measurable (sourcePositiveTruncation X n) :=
    ENNReal.measurable_toReal.comp (hX.min measurable_const)
  apply MemLp.of_bound hMeas.aestronglyMeasurable (n : ℝ)
  filter_upwards with ω
  rw [sourcePositiveTruncation, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (X ω) (n : ℝ≥0∞))
  simpa using h

/-- The source truncations preserve order. -/
theorem sourcePositiveTruncation_mono
    {Ω : Type*} (X : Ω → ℝ≥0∞) : Monotone (sourcePositiveTruncation X) := by
  intro i j hij ω
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)
  · exact min_le_min le_rfl (by exact_mod_cast hij)

/-- The embedded real truncations have supremum exactly X, also at X=∞. -/
theorem sourcePositiveTruncation_iSup
    {Ω : Type*} (X : Ω → ℝ≥0∞) (ω : Ω) :
    (⨆ n, ENNReal.ofReal (sourcePositiveTruncation X n ω)) = X ω := by
  have hPoint (n : ℕ) : ENNReal.ofReal (sourcePositiveTruncation X n ω) =
      min (X ω) (n : ℝ≥0∞) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  simp_rw [hPoint]
  have h := (iSup_inf_eq (fun n : ℕ => (n : ℝ≥0∞)) (X ω)).symm
  simpa [ENNReal.iSup_natCast, min_comm] using h

/-- The actual source candidate: supremum of the projected bounded
truncations, each obtained from the Hilbert orthogonal projection. -/
noncomputable def sourcePositiveConditionalCandidate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ n, ENNReal.ofReal (sourceL2ConditionalProjection μ B hB
    (sourcePositiveTruncation X n) (sourcePositiveTruncation_memLp μ X hX n) ω)

/-- Exact B-measurability of the source extended candidate. -/
theorem sourcePositiveCandidate_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    Measurable[B] (sourcePositiveConditionalCandidate μ B hB X hX) :=
  Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
    (sourceL2Projection_stronglyMeasurable μ B hB (sourcePositiveTruncation X n)
      (sourcePositiveTruncation_memLp μ X hX n)).measurable

/-- Linearity and positivity of projections make the projected truncations
increase AE, the exact source step before applying MCT. -/
theorem sourcePositiveCandidate_projected_monotone_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    ∀ᵐ ω ∂μ, Monotone (fun n => sourceL2ConditionalProjection μ B hB
      (sourcePositiveTruncation X n) (sourcePositiveTruncation_memLp μ X hX n) ω) := by
  have hStep (n : ℕ) := sourceL2Projection_mono μ B hB
    (sourcePositiveTruncation X n) (sourcePositiveTruncation X (n + 1))
    (sourcePositiveTruncation_memLp μ X hX n) (sourcePositiveTruncation_memLp μ X hX (n + 1))
    (Filter.Eventually.of_forall (sourcePositiveTruncation_mono X (Nat.le_succ n)))
  filter_upwards [ae_all_iff.mpr hStep] with ω hω
  exact monotone_nat_of_le_succ hω

/-- The source event-test identity, proved by MCT on projected truncations,
the L² projection event tests, and MCT on X∧n. -/
theorem sourcePositiveCandidate_setLIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (A : Set Ω) (hA : MeasurableSet[B] A) :
    ∫⁻ ω in A, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ = ∫⁻ ω in A, X ω ∂μ := by
  let T := sourcePositiveTruncation X
  let P : ℕ → Ω → ℝ := fun n => sourceL2ConditionalProjection μ B hB (T n)
    (sourcePositiveTruncation_memLp μ X hX n)
  have hPMeas (n : ℕ) : Measurable[mΩ] (fun ω => ENNReal.ofReal (P n ω)) :=
    ENNReal.measurable_ofReal.comp ((sourceL2Projection_stronglyMeasurable μ B hB _ _).mono hB).measurable
  have hPMono (n : ℕ) : ∀ᵐ ω ∂μ.restrict A,
      ENNReal.ofReal (P n ω) ≤ ENNReal.ofReal (P (n + 1) ω) := by
    apply ae_restrict_of_ae
    exact (sourcePositiveCandidate_projected_monotone_ae μ B hB X hX).mono
      fun ω hω => ENNReal.ofReal_le_ofReal (hω (Nat.le_succ n))
  have hPPos (n : ℕ) : 0 ≤ᵐ[μ] P n :=
    sourceL2Projection_nonneg μ B hB _ _ (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hTInt (n : ℕ) : Integrable (T n) μ :=
    memLp_one_iff_integrable.mp ((sourcePositiveTruncation_memLp μ X hX n).mono_exponent one_le_two)
  have hPInt (n : ℕ) : Integrable (P n) μ := (sourceL2Projection_memLp_and_integrable μ B hB _ _).2
  have hTerm (n : ℕ) : (∫⁻ ω in A, ENNReal.ofReal (P n ω) ∂μ) =
      ∫⁻ ω in A, ENNReal.ofReal (T n ω) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hPInt n).integrableOn (ae_restrict_of_ae (hPPos n)),
      ← ofReal_integral_eq_lintegral_ofReal (hTInt n).integrableOn
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact congrArg ENNReal.ofReal (sourceL2Projection_setIntegral_eq μ B hB _ _ A hA)
  have hTMeas (n : ℕ) : Measurable[mΩ] (fun ω => ENNReal.ofReal (T n ω)) := by
    exact ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (hX.min measurable_const))
  have hTMono : Monotone (fun n ω => ENNReal.ofReal (T n ω)) := by
    intro i j hij ω
    exact ENNReal.ofReal_le_ofReal (sourcePositiveTruncation_mono X hij ω)
  calc
    ∫⁻ ω in A, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ =
        ⨆ n, ∫⁻ ω in A, ENNReal.ofReal (P n ω) ∂μ := lintegral_iSup_ae hPMeas hPMono
    _ = ⨆ n, ∫⁻ ω in A, ENNReal.ofReal (T n ω) ∂μ := iSup_congr hTerm
    _ = ∫⁻ ω in A, ⨆ n, ENNReal.ofReal (T n ω) ∂μ := (lintegral_iSup hTMeas hTMono).symm
    _ = ∫⁻ ω in A, X ω ∂μ := lintegral_congr (sourcePositiveTruncation_iSup X)

/-- The candidate is the AE limit of the projected truncations, not only
an existential solution of the event tests. -/
theorem sourcePositiveCandidate_projected_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (sourceL2ConditionalProjection μ B hB
      (sourcePositiveTruncation X n) (sourcePositiveTruncation_memLp μ X hX n) ω)) atTop
      (𝓝 (sourcePositiveConditionalCandidate μ B hB X hX ω)) := by
  filter_upwards [sourcePositiveCandidate_projected_monotone_ae μ B hB X hX] with ω hω
  exact tendsto_atTop_iSup (fun i j hij => ENNReal.ofReal_le_ofReal (hω hij))

end ProSto.Conditioning
