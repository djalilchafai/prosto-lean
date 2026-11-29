import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Integer-part squeeze for the strong law of a Poisson process

Source: `ch-poisson.tex`, theorem `pps-lgn-tlc`, lines 985–992. This module
formalizes only the deterministic squeeze in the text: monotonicity bounds a
real-time path at `t` by its values at `⌊t⌋` and `⌊t⌋+1`; the ratios at both
integer sequences have the same limit. The process-specific hypotheses and
the iid increment strong law are assembled in a separate module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace ProSto.Poisson

/-- If `f` is nondecreasing and its ratios converge along integer times, then
its ratios converge along all real times. The proof uses the source's bounds
at `⌊t⌋` and `⌊t⌋+1`, together with `⌊t⌋/t→1`. -/
theorem tendsto_ratio_atTop_of_monotone
    (f : ℝ → ℝ) (ell : ℝ)
    (hmono : Monotone f)
    (hseq : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 ell)) :
    Tendsto (fun t : ℝ => f t / t) atTop (𝓝 ell) := by
  have hfloorNat : Tendsto (fun t : ℝ => Nat.floor t) atTop atTop :=
    tendsto_nat_floor_atTop
  have hfloorReal : Tendsto (fun t : ℝ => (Nat.floor t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfloorNat
  have hfloorSucc : Tendsto (fun t : ℝ => Nat.floor t + 1) atTop atTop :=
    tendsto_atTop_mono (by intro t; exact Nat.le_succ _) hfloorNat
  have hloSeq : Tendsto (fun t : ℝ => f (Nat.floor t) / (Nat.floor t : ℝ)) atTop
      (𝓝 ell) := by
    convert hseq.comp hfloorNat using 1 <;> ext t <;> rfl
  have hupSeq : Tendsto (fun t : ℝ =>
      f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) atTop (𝓝 ell) := by
    convert hseq.comp hfloorSucc using 1 <;> ext t <;> simp [Nat.cast_add]
  have hloFactor : Tendsto (fun t : ℝ => (Nat.floor t : ℝ) / t) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hupFactor : Tendsto (fun t : ℝ => ((Nat.floor t + 1 : ℕ) : ℝ) / t)
      atTop (𝓝 1) := by
    have hsum := hloFactor.add hinv
    have heq : (fun t : ℝ => ((Nat.floor t + 1 : ℕ) : ℝ) / t) =ᶠ[atTop]
        fun t => (Nat.floor t : ℝ) / t + 1 / t := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp [ne_of_gt ht]
      simp [Nat.cast_add]
    simpa using hsum.congr' heq.symm
  have hloProd : Tendsto (fun t : ℝ =>
      (f (Nat.floor t) / (Nat.floor t : ℝ)) * ((Nat.floor t : ℝ) / t))
      atTop (𝓝 ell) := by
    simpa using hloSeq.mul hloFactor
  have hupProd : Tendsto (fun t : ℝ =>
      (f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) *
        (((Nat.floor t + 1 : ℕ) : ℝ) / t)) atTop (𝓝 ell) := by
    simpa using hupSeq.mul hupFactor
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hfloorPos : ∀ᶠ t : ℝ in atTop, 0 < (Nat.floor t : ℝ) := by
    filter_upwards [hfloorReal.eventually_gt_atTop 0] with t ht
    exact ht
  have hfloorLe : ∀ᶠ t : ℝ in atTop, (Nat.floor t : ℝ) ≤ t := by
    filter_upwards [hpos] with t ht
    exact Nat.floor_le ht.le
  have htimeLe : ∀ᶠ t : ℝ in atTop, t ≤ (Nat.floor t : ℝ) + 1 := by
    filter_upwards [] with t
    exact (Nat.lt_floor_add_one t).le
  have hloEq : (fun t : ℝ =>
      (f (Nat.floor t) / (Nat.floor t : ℝ)) * ((Nat.floor t : ℝ) / t)) =ᶠ[atTop]
      fun t => f (Nat.floor t) / t := by
    filter_upwards [hfloorPos, hpos] with t hft ht
    field_simp [ne_of_gt hft, ne_of_gt ht]
  have hupEq : (fun t : ℝ =>
      (f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) *
        (((Nat.floor t + 1 : ℕ) : ℝ) / t)) =ᶠ[atTop]
      fun t => f (Nat.floor t + 1) / t := by
    filter_upwards [hpos] with t ht
    have hn : (Nat.floor t + 1 : ℕ) ≠ 0 := by omega
    field_simp [ne_of_gt ht, hn]
  have hloBound : ∀ᶠ t : ℝ in atTop,
      f (Nat.floor t) / t ≤ f t / t := by
    filter_upwards [hpos, hfloorLe] with t ht hft
    exact div_le_div_of_nonneg_right (hmono hft) ht.le
  have hupBound : ∀ᶠ t : ℝ in atTop,
      f t / t ≤ f (Nat.floor t + 1) / t := by
    filter_upwards [hpos, htimeLe] with t ht hft
    exact div_le_div_of_nonneg_right (hmono hft) ht.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloProd hupProd
  · filter_upwards [hloEq, hloBound] with t heq hbound
    rw [heq]
    exact hbound
  · filter_upwards [hupEq, hupBound] with t heq hbound
    rw [heq]
    exact hbound

end ProSto.Poisson

namespace ProSto.Poisson

/-- Source-domain version of the integer-part squeeze: time ranges over
`ℝ≥0`. The floor and denominator estimates are proved directly on this
domain, so the process is never extended to negative times. -/
theorem tendsto_ratio_atTop_of_monotone_nnreal
    (f : ℝ≥0 → ℝ) (ell : ℝ)
    (hmono : Monotone f)
    (hseq : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 ell)) :
    Tendsto (fun t : ℝ≥0 => f t / (t : ℝ)) atTop (𝓝 ell) := by
  have hfloorNat : Tendsto (fun t : ℝ≥0 => Nat.floor t) atTop atTop :=
    tendsto_nat_floor_atTop
  have hfloorReal : Tendsto (fun t : ℝ≥0 => (Nat.floor t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfloorNat
  have hfloorSucc : Tendsto (fun t : ℝ≥0 => Nat.floor t + 1) atTop atTop :=
    tendsto_atTop_mono (by intro t; exact Nat.le_succ _) hfloorNat
  have hloSeq : Tendsto (fun t : ℝ≥0 => f (Nat.floor t) / (Nat.floor t : ℝ))
      atTop (𝓝 ell) := by
    convert hseq.comp hfloorNat using 1 <;> ext t <;> rfl
  have hupSeq : Tendsto (fun t : ℝ≥0 =>
      f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) atTop (𝓝 ell) := by
    convert hseq.comp hfloorSucc using 1 <;> ext t <;> simp [Nat.cast_add]
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hloFactor : Tendsto (fun t : ℝ≥0 => (Nat.floor t : ℝ) / (t : ℝ))
      atTop (𝓝 1) := by
    convert tendsto_nat_floor_div_atTop.comp hcoe using 1
    ext t
    change (Nat.floor t : ℝ) / (t : ℝ) =
      (Nat.floor (t : ℝ) : ℝ) / (t : ℝ)
    have hf := congrArg (fun n : ℕ => (n : ℝ)) (Nonneg.nat_floor_coe t)
    exact congrArg (fun x : ℝ => x / (t : ℝ)) hf.symm
  have hinv : Tendsto (fun t : ℝ≥0 => (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    convert tendsto_inv_atTop_zero.comp hcoe using 1 <;> ext t <;> simp [one_div]
  have hupFactor : Tendsto (fun t : ℝ≥0 =>
      ((Nat.floor t + 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have hsum := hloFactor.add hinv
    have heq : (fun t : ℝ≥0 => ((Nat.floor t + 1 : ℕ) : ℝ) / (t : ℝ)) =ᶠ[atTop]
        fun t => (Nat.floor t : ℝ) / (t : ℝ) + 1 / (t : ℝ) := by
      filter_upwards [hcoe.eventually_gt_atTop 0] with t ht
      field_simp [ne_of_gt ht]
      simp [Nat.cast_add]
    simpa using hsum.congr' heq.symm
  have hloProd : Tendsto (fun t : ℝ≥0 =>
      (f (Nat.floor t) / (Nat.floor t : ℝ)) * ((Nat.floor t : ℝ) / (t : ℝ)))
      atTop (𝓝 ell) := by
    simpa using hloSeq.mul hloFactor
  have hupProd : Tendsto (fun t : ℝ≥0 =>
      (f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) *
        (((Nat.floor t + 1 : ℕ) : ℝ) / (t : ℝ))) atTop (𝓝 ell) := by
    simpa using hupSeq.mul hupFactor
  have hpos : ∀ᶠ t : ℝ≥0 in atTop, 0 < (t : ℝ) :=
    hcoe.eventually_gt_atTop 0
  have hfloorPos : ∀ᶠ t : ℝ≥0 in atTop, 0 < (Nat.floor t : ℝ) := by
    filter_upwards [hfloorReal.eventually_gt_atTop 0] with t ht
    exact ht
  have hfloorLe : ∀ᶠ t : ℝ≥0 in atTop, (Nat.floor t : ℝ) ≤ (t : ℝ) := by
    filter_upwards [] with t
    exact_mod_cast (Nat.floor_le t.2)
  have htimeLe : ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ) ≤ (Nat.floor t : ℝ) + 1 := by
    filter_upwards [] with t
    exact_mod_cast (Nat.lt_floor_add_one t).le
  have hloEq : (fun t : ℝ≥0 =>
      (f (Nat.floor t) / (Nat.floor t : ℝ)) * ((Nat.floor t : ℝ) / (t : ℝ))) =ᶠ[atTop]
      fun t => f (Nat.floor t) / (t : ℝ) := by
    filter_upwards [hfloorPos, hpos] with t hft ht
    field_simp [ne_of_gt hft, ne_of_gt ht]
  have hupEq : (fun t : ℝ≥0 =>
      (f (Nat.floor t + 1) / ((Nat.floor t + 1 : ℕ) : ℝ)) *
        (((Nat.floor t + 1 : ℕ) : ℝ) / (t : ℝ))) =ᶠ[atTop]
      fun t => f (Nat.floor t + 1) / (t : ℝ) := by
    filter_upwards [hpos] with t ht
    have hn : (Nat.floor t + 1 : ℕ) ≠ 0 := by omega
    field_simp [ne_of_gt ht, hn]
  have hloBound : ∀ᶠ t : ℝ≥0 in atTop,
      f (Nat.floor t) / (t : ℝ) ≤ f t / (t : ℝ) := by
    filter_upwards [hpos, hfloorLe] with t ht hft
    exact div_le_div_of_nonneg_right (hmono hft) (le_of_lt ht)
  have hupBound : ∀ᶠ t : ℝ≥0 in atTop,
      f t / (t : ℝ) ≤ f (Nat.floor t + 1) / (t : ℝ) := by
    filter_upwards [hpos, htimeLe] with t ht hft
    exact div_le_div_of_nonneg_right (hmono hft) (le_of_lt ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloProd hupProd
  · filter_upwards [hloEq, hloBound] with t heq hbound
    rw [heq]
    exact hbound
  · filter_upwards [hupEq, hupBound] with t heq hbound
    rw [heq]
    exact hbound

end ProSto.Poisson
