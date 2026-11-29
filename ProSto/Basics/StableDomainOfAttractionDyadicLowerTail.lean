import ProSto.Basics.StableDomainOfAttractionDyadicTailBound
import Mathlib.Analysis.SpecificLimits.Basic

/-! Derived lower tail estimates on expanding dyadic scales. These are
used to dispose of the bounded core in truncated second moments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_dyadic_lower_tail (μ : Measure ℝ) (R c : ℝ)
    (hR : 0 < R) (hc : 0 < c)
    (hstep : ∀ y : ℝ, R ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) (k : ℕ) :
    stableDomainAbsoluteTail μ R/c^k ≤ stableDomainAbsoluteTail μ ((2 : ℝ)^k*R) := by
  have hd : ((2 : ℝ)^k*R)/(2 : ℝ)^k = R := by
    field_simp
  have hh := stableDomain_dyadic_tail_iterate μ R c hR hc.le hstep
    ((2 : ℝ)^k*R) k (by rw [hd])
  rw [hd] at hh
  apply (div_le_iff₀ (pow_pos hc k)).mpr
  simpa only [mul_comm] using hh

theorem stableDomain_dyadic_tail_square_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R c x : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hstep : ∀ y : ℝ, R ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) (k : ℕ)
    (hlo : (2 : ℝ)^k*R ≤ x) (hhi : x ≤ (2 : ℝ)^(k+1)*R) :
    ((4/c)^k)*(R^2*stableDomainAbsoluteTail μ R/c) ≤
      x^2*stableDomainAbsoluteTail μ x := by
  have htail := (stableDomain_dyadic_lower_tail μ R c hR hc hstep (k+1)).trans
    (stableDomainAbsoluteTail_antitone μ hhi)
  have hx : 0 ≤ x := (mul_pos (by positivity) hR).le.trans hlo
  have hs : ((2 : ℝ)^k*R)^2 ≤ x^2 := by
    exact sq_le_sq₀ (by positivity) hx |>.mpr hlo
  calc
    _ = ((2 : ℝ)^k*R)^2*(stableDomainAbsoluteTail μ R/c^(k+1)) := by
      have he : ((2 : ℝ)^k)^2 = (4 : ℝ)^k := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      rw [div_pow,pow_succ c k,mul_pow,he]
      field_simp
      <;> ring
    _ ≤ x^2*stableDomainAbsoluteTail μ x :=
      mul_le_mul hs htail (div_nonneg (stableDomain_absolute_tail_nonneg μ R) (by positivity))
        (sq_nonneg x)

end ProSto.Basics
