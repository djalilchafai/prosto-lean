import ProSto.Appendices.TotalVariationSetSupremum

/-!
# Countable overlap formula for total variation

Source: `ch-appendices.tex`, Lemma `vt`, item (iv), proof lines 73–78.
The argument rewrites each minimum as half the sum minus the absolute
difference, then uses the probability normalizations and item (iii).
-/

namespace ProSto.Appendices

noncomputable section

/-- The common mass of two countable point-mass functions. -/
def countableOverlap {α : Type*} (μ ν : α → ℝ) : ℝ :=
  ∑' x, min (μ x) (ν x)

private theorem min_eq_sum_sub_abs_div_two (a b : ℝ) :
    min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private theorem summable_min_of_nonneg {α : Type*}
    (μ ν : α → ℝ) (hμ : Summable μ)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hν_nonneg : ∀ x, 0 ≤ ν x) :
    Summable (fun x => min (μ x) (ν x)) := by
  apply Summable.of_norm_bounded hμ.abs
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hμ_nonneg x) (hν_nonneg x)),
    abs_of_nonneg (hμ_nonneg x)]
  exact min_le_left _ _

/-- The source's item (iv): the common overlap mass is one minus total
variation, for countable probability mass functions. -/
theorem countableOverlap_eq_one_sub_totalVariation
    {α : Type*} [Countable α]
    (μ ν : α → ℝ)
    (hμ : HasSum μ 1) (hν : HasSum ν 1)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hν_nonneg : ∀ x, 0 ≤ ν x) :
    countableOverlap μ ν = 1 - setSupTotalVariation μ ν := by
  have hμsum := hμ.summable
  have hνsum := hν.summable
  have hd : Summable (fun x => μ x - ν x) := hμsum.sub hνsum
  have habs : Summable (fun x => |μ x - ν x|) := hd.abs
  have hmin := summable_min_of_nonneg μ ν hμsum hμ_nonneg hν_nonneg
  have hformula : ∀ x, min (μ x) (ν x) =
      (μ x + ν x - |μ x - ν x|) / 2 :=
    fun x => min_eq_sum_sub_abs_div_two (μ x) (ν x)
  have htsum : countableOverlap μ ν =
      ((∑' x, μ x) + (∑' x, ν x) - ∑' x, |μ x - ν x|) / 2 := by
    unfold countableOverlap
    rw [show (fun x => min (μ x) (ν x)) =
      (fun x => (μ x + ν x - |μ x - ν x|) / 2) from funext hformula]
    rw [tsum_div_const]
    congr 1
    rw [Summable.tsum_sub (hμsum.add hνsum) habs]
    rw [Summable.tsum_add hμsum hνsum]
  rw [htsum, hμ.tsum_eq, hν.tsum_eq]
  rw [setSupTotalVariation_eq_countableTotalVariation μ ν hμ hν]
  unfold countableTotalVariation
  ring

private theorem countableOverlap_eq_zero_iff_supports_disjoint
    {α : Type*} [Countable α]
    (μ ν : α → ℝ)
    (hμ : HasSum μ 1) (_hν : HasSum ν 1)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hν_nonneg : ∀ x, 0 ≤ ν x) :
    countableOverlap μ ν = 0 ↔
      Disjoint {x | μ x ≠ 0} {x | ν x ≠ 0} := by
  have hmin := summable_min_of_nonneg μ ν hμ.summable hμ_nonneg hν_nonneg
  constructor
  · intro hzero
    rw [Set.disjoint_left]
    intro x hμx hνx
    have hterm_nonneg : 0 ≤ min (μ x) (ν x) :=
      le_min (hμ_nonneg x) (hν_nonneg x)
    have hterm_le : min (μ x) (ν x) ≤ countableOverlap μ ν := by
      have h := hmin.sum_le_tsum ({x} : Finset α) (by
        intro y hy
        exact le_min (hμ_nonneg y) (hν_nonneg y))
      simpa [countableOverlap] using h
    have hterm_zero : min (μ x) (ν x) = 0 := by
      rw [hzero] at hterm_le
      exact le_antisymm hterm_le hterm_nonneg
    have hμpos : 0 < μ x := lt_of_le_of_ne (hμ_nonneg x) (Ne.symm hμx)
    have hνpos : 0 < ν x := lt_of_le_of_ne (hν_nonneg x) (Ne.symm hνx)
    have hminpos : 0 < min (μ x) (ν x) := lt_min hμpos hνpos
    rw [hterm_zero] at hminpos
    exact (lt_irrefl 0 hminpos)
  · intro hdisj
    have hterm : ∀ x, min (μ x) (ν x) = 0 := by
      intro x
      by_contra hne
      have hminpos : 0 < min (μ x) (ν x) :=
        lt_of_le_of_ne (le_min (hμ_nonneg x) (hν_nonneg x)) (Ne.symm hne)
      have hμpos : 0 < μ x := lt_of_lt_of_le hminpos (min_le_left _ _)
      have hνpos : 0 < ν x := lt_of_lt_of_le hminpos (min_le_right _ _)
      have hμx : μ x ≠ 0 := ne_of_gt hμpos
      have hνx : ν x ≠ 0 := ne_of_gt hνpos
      exact hdisj.le_bot ⟨hμx, hνx⟩
    unfold countableOverlap
    simp [hterm]

/-- For probability masses on a countable space, total variation is one
exactly when their point supports are disjoint, as stated after item (iv). -/
theorem setSupTotalVariation_eq_one_iff_supports_disjoint
    {α : Type*} [Countable α]
    (μ ν : α → ℝ)
    (hμ : HasSum μ 1) (hν : HasSum ν 1)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hν_nonneg : ∀ x, 0 ≤ ν x) :
    setSupTotalVariation μ ν = 1 ↔
      Disjoint {x | μ x ≠ 0} {x | ν x ≠ 0} := by
  have hoverlap := countableOverlap_eq_one_sub_totalVariation μ ν hμ hν
    hμ_nonneg hν_nonneg
  rw [← countableOverlap_eq_zero_iff_supports_disjoint μ ν hμ hν hμ_nonneg hν_nonneg]
  constructor
  · intro h
    rw [hoverlap, h]
    ring
  · intro h
    rw [hoverlap] at h
    linarith

end
end ProSto.Appendices
