import ProSto.Basics.StableLevyRareJumpProbabilities
import ProSto.Basics.StableLevyFiniteMeasureNormalization

/-! Actual original-law conditional large-jump marks. The intensity factor
n cancels by a proved normalization identity only for positive rows.
Positive conditioning mass and the mark weak limit are derived from the
primitive tail hypotheses; no beta, Poisson or mark-limit contract is used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLargeJumpMarkFiniteMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨(μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|},inferInstance⟩

def stableLevyLargeJumpMarkProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (stableLevyLargeJumpMarkFiniteMeasure μ a ε n).normalize

theorem stableLevyLargeJumpMarkFiniteMeasure_intensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    stableDomainRestrictedJumpFiniteMeasure μ a ε n = (n : ℝ≥0) • stableLevyLargeJumpMarkFiniteMeasure μ a ε n := by
  apply Subtype.ext
  change (n • μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|} =
    (n : ℝ≥0) • (μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|}
  rw [Measure.restrict_smul,Nat.cast_smul_eq_nsmul]

theorem stableLevyLargeJumpMarkProbability_eq_intensity_normalize (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n) :
    stableDomainRestrictedJumpProbability μ a ε n = stableLevyLargeJumpMarkProbability μ a ε n := by
  unfold stableDomainRestrictedJumpProbability stableLevyLargeJumpMarkProbability
  rw [stableLevyLargeJumpMarkFiniteMeasure_intensity]
  exact stableLevy_finite_measure_normalize_smul _ _ (by exact_mod_cast hn.ne')

theorem stableLevyLargeJumpMarkFiniteMeasure_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    ((stableLevyLargeJumpMarkFiniteMeasure μ a ε n).mass : ℝ) = (stableLevyRareJumpProbability μ a ε n : ℝ) := by
  change ((stableLevyLargeJumpMarkFiniteMeasure μ a ε n) univ : ℝ) = μ.real (stableLevyLargeJumpEvent (a n) ε)
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn]
  change ((μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|}).real univ = _
  rw [measureReal_restrict_apply_univ,measureReal_def,Measure.map_apply (f := fun x : ℝ => x/a n) (by fun_prop)
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ => |x|))).measurableSet]
  rfl

theorem stableLevyLargeJumpMarkProbability_conditional (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hp : 0 < (stableLevyRareJumpProbability μ a ε n : ℝ))
    (s : Set ℝ) (hs : MeasurableSet s) :
    (stableLevyLargeJumpMarkProbability μ a ε n : Measure ℝ).real s =
      (stableLevyRareJumpProbability μ a ε n : ℝ)⁻¹*
        μ.real ((fun x => x/a n) ⁻¹' s ∩ stableLevyLargeJumpEvent (a n) ε) := by
  have hnon : stableLevyLargeJumpMarkFiniteMeasure μ a ε n ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    intro hz
    have hreal := stableLevyLargeJumpMarkFiniteMeasure_mass μ a ε n
    rw [hz,NNReal.coe_zero] at hreal
    linarith
  rw [stableLevyLargeJumpMarkProbability,FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hnon,
    measureReal_nnreal_smul_apply,NNReal.coe_inv,stableLevyLargeJumpMarkFiniteMeasure_mass]
  congr 1
  change ((μ.map (fun x => x/a n)).restrict {x : ℝ | ε < |x|}).real s = _
  rw [measureReal_restrict_apply hs,measureReal_def,Measure.map_apply (f := fun x : ℝ => x/a n) (by fun_prop)
    (hs.inter (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : ℝ => |x|))).measurableSet)]
  rfl

theorem stableLevyLargeJumpMarkProbability_weak_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (stableLevyLargeJumpMarkProbability μ a ε) atTop
      (𝓝 (stableLevyTruncatedJumpProbabilityMeasure α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε)) := by
  apply (stableDomain_restricted_jump_weak_limit μ h a ha ε hε).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact stableLevyLargeJumpMarkProbability_eq_intensity_normalize μ a ε n hn

end ProSto.Basics
