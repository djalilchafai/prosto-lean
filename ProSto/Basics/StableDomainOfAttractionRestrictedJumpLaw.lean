import ProSto.Basics.StableDomainOfAttractionScaledBoundaryAtoms
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Actual original-law jumps away from zero, normalized as probability
laws. At zero mass the standard finite-measure normalization is used;
nonzero mass is derived eventually from the actual tail-domain inputs. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableDomainRestrictedJumpFiniteMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨(stableDomainScaledJumpMeasure μ a n).restrict {x : ℝ | ε < |x|},inferInstance⟩

def stableDomainRestrictedJumpProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (stableDomainRestrictedJumpFiniteMeasure μ a ε n).normalize

theorem stableDomainRestrictedJumpFiniteMeasure_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < a n) :
    ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ) =
      (n : ℝ)*stableDomainAbsoluteTail μ (ε*a n) := by
  change ((stableDomainRestrictedJumpFiniteMeasure μ a ε n) Set.univ : ℝ) = _
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn]
  change ((stableDomainScaledJumpMeasure μ a n).restrict {x : ℝ | ε < |x|}).real univ = _
  rw [measureReal_restrict_apply_univ,stableDomain_scaled_absolute_mass μ a n hn]

theorem stableDomainRestrictedJumpFiniteMeasure_nonzero_eventually (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α p : ℝ} (h : StableDomainOfAttractionTails μ α p)
    (a : ℕ → ℝ) (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, stableDomainRestrictedJumpFiniteMeasure μ a ε n ≠ 0 := by
  have hm : Tendsto (fun n => ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ))
      atTop (𝓝 (ε^(-α))) := by
    simp_rw [stableDomainRestrictedJumpFiniteMeasure_mass μ a ε _ (ha.positive _)]
    exact stableDomain_scaled_tail_limit μ h a ha ε hε
  filter_upwards [hm.eventually (eventually_gt_nhds (rpow_pos_of_pos hε (-α)))] with n hn
  apply (FiniteMeasure.mass_nonzero_iff (stableDomainRestrictedJumpFiniteMeasure μ a ε n)).mp
  exact ne_of_gt (by exact_mod_cast hn)

theorem stableDomainRestrictedJumpProbability_measureReal (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : ℕ → ℝ) (ε : ℝ) (n : ℕ)
    (hn : stableDomainRestrictedJumpFiniteMeasure μ a ε n ≠ 0) (s : Set ℝ) :
    (stableDomainRestrictedJumpProbability μ a ε n : Measure ℝ).real s =
      ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ)⁻¹*
        ((stableDomainRestrictedJumpFiniteMeasure μ a ε n : Measure ℝ).real s) := by
  rw [stableDomainRestrictedJumpProbability,FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn,
    measureReal_nnreal_smul_apply,NNReal.coe_inv]

end ProSto.Basics
