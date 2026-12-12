import Mathlib

/-!
# Pointwise convergence implies total-variation convergence on a countable space

Source: `ch-appendices.tex`, Lemma `vtcvl`, implication (ii)⇒(iii), proof
lines 131–148. The proof follows the text: choose a finite set carrying all but
a small amount of the limiting mass; use pointwise convergence on that finite
set; bound the complementary absolute-difference sum by the two tails; and
control the approximating tail by the finite-set discrepancy plus the limiting
tail. Since the course's set-supremum TV has not been defined for countable
PMFs in this development, `countableTotalVariation` is the half-`ℓ¹` formula
from item (iii), expressed as a real `tsum`.
-/

open Filter Topology

namespace ProSto.Appendices

noncomputable section

/-- Countable-space total variation in the half-`ℓ¹` form of `vt`, item (iii).
The sum is a `tsum` over all states. -/
def countableTotalVariation {α : Type*} (μ ν : α → ℝ) : ℝ :=
  (∑' x, |μ x - ν x|) / 2

/-- A probability mass with a `HasSum` normalization has a finite set whose
complement carries arbitrarily little mass. This is the finite-set choice in
the source proof of `vtcvl` (ii)⇒(iii). -/
theorem exists_finite_set_small_tail {α : Type*} [Countable α]
    (μ : α → ℝ) (hμ : HasSum μ 1) (hμ_nonneg : ∀ x, 0 ≤ μ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset α, (∑' x : (Aᶜ : Set α), μ x) < ε := by
  have hnear : ∃ A : Finset α, dist (∑ x ∈ A, μ x) 1 < ε := by
    have hTendsto : Tendsto (fun s : Finset α => ∑ x ∈ s, μ x) atTop (𝓝 1) := hμ
    obtain ⟨A, hA⟩ := (hTendsto.eventually (Metric.ball_mem_nhds 1 hε)).exists
    exact ⟨A, hA⟩
  obtain ⟨A, hA⟩ := hnear
  refine ⟨A, ?_⟩
  have hdecomp := hμ.summable.sum_add_tsum_compl (s := A)
  rw [hμ.tsum_eq] at hdecomp
  have htail_nonneg : 0 ≤ ∑' x : (Aᶜ : Set α), μ x := tsum_nonneg fun x => hμ_nonneg x
  have hsum_le : (∑ x ∈ A, μ x) ≤ 1 := by linarith
  have htail_eq : (∑' x : (Aᶜ : Set α), μ x) = 1 - ∑ x ∈ A, μ x := by linarith
  rw [htail_eq]
  rw [Real.dist_eq] at hA
  have hpartial_nonneg : 0 ≤ ∑ x ∈ A, μ x := Finset.sum_nonneg fun x hx => hμ_nonneg x
  have hpartial_le : (∑ x ∈ A, μ x) ≤ 1 := hsum_le
  rw [abs_of_nonpos (by linarith : (∑ x ∈ A, μ x) - 1 ≤ 0)] at hA
  linarith

/-- Pointwise convergence of probability masses implies convergence in the
half-`ℓ¹` total-variation formula. The proof is the source's finite-set/tail
argument, not a packaged convergence theorem. -/
theorem pointwise_convergence_implies_countableTV_tendsto
    {α : Type*} [Countable α]
    (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hμ : HasSum μ 1)
    (hμ_nonneg : ∀ x, 0 ≤ μ x)
    (hμn : ∀ n, HasSum (μn n) 1)
    (hμn_nonneg : ∀ n x, 0 ≤ μn n x)
    (hpointwise : ∀ x, Tendsto (fun n => μn n x) atTop (𝓝 (μ x))) :
    Tendsto (fun n => countableTotalVariation (μn n) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, htailμ⟩ := exists_finite_set_small_tail μ hμ hμ_nonneg
    (show 0 < ε / 8 by positivity)
  have hterm (x : α) : Tendsto (fun n => |μn n x - μ x|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => μn n x - μ x) atTop (𝓝 (μ x - μ x)) :=
      (hpointwise x).sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => μ x) atTop (𝓝 (μ x)))
    convert (continuous_abs.tendsto (μ x - μ x)).comp hsub using 1
    · funext n
      rfl
    · simp
  have hfinite : Tendsto (fun n => ∑ x ∈ A, |μn n x - μ x|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum A (fun x hx => hterm x)
  have hfinite_eventually : ∀ᶠ n in atTop,
      dist (∑ x ∈ A, |μn n x - μ x|) 0 < ε / 8 :=
    hfinite.eventually (Metric.ball_mem_nhds 0 (by positivity))
  filter_upwards [hfinite_eventually] with n hfinite_close
  have hfinite_nonneg : 0 ≤ ∑ x ∈ A, |μn n x - μ x| :=
    Finset.sum_nonneg fun x hx => abs_nonneg _
  have hfinite_bound : (∑ x ∈ A, |μn n x - μ x|) < ε / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg hfinite_nonneg] using hfinite_close
  let d : α → ℝ := fun x => |μn n x - μ x|
  have hd_nonneg : ∀ x, 0 ≤ d x := fun x => abs_nonneg _
  have hd_le : ∀ x, d x ≤ μn n x + μ x := by
    intro x
    dsimp [d]
    calc
      |μn n x - μ x| ≤ |μn n x| + |μ x| := by
        simpa using abs_sub_le (μn n x) 0 (μ x)
      _ = μn n x + μ x := by
        rw [abs_of_nonneg (hμn_nonneg n x), abs_of_nonneg (hμ_nonneg x)]
  have hd_summable : Summable d :=
    Summable.of_nonneg_of_le (fun x => abs_nonneg (μn n x - μ x))
      hd_le ((hμn n).summable.add hμ.summable)
  have hsplit := hd_summable.sum_add_tsum_compl (s := A)
  have htail_abs_le :
      (∑' x : (Aᶜ : Set α), d x) ≤
        (∑' x : (Aᶜ : Set α), μn n x) + (∑' x : (Aᶜ : Set α), μ x) := by
    calc
      (∑' x : (Aᶜ : Set α), d x) ≤
          ∑' x : (Aᶜ : Set α), (μn n x + μ x) :=
        Summable.tsum_le_tsum (fun x => hd_le x)
          (hd_summable.subtype (· ∈ (Aᶜ : Set α)))
          (((hμn n).summable.subtype (· ∈ (Aᶜ : Set α))).add
            (hμ.summable.subtype (· ∈ (Aᶜ : Set α))))
      _ = (∑' x : (Aᶜ : Set α), μn n x) +
          (∑' x : (Aᶜ : Set α), μ x) := by
            convert Summable.tsum_add
              ((hμn n).summable.subtype (· ∈ (Aᶜ : Set α)))
              (hμ.summable.subtype (· ∈ (Aᶜ : Set α))) using 1 <;> rfl
  have htailn_decomp := (hμn n).summable.sum_add_tsum_compl (s := A)
  rw [(hμn n).tsum_eq] at htailn_decomp
  have htailμ_decomp := hμ.summable.sum_add_tsum_compl (s := A)
  rw [hμ.tsum_eq] at htailμ_decomp
  have hfinite_mass_diff :
      (∑ x ∈ A, μ x) - (∑ x ∈ A, μn n x) ≤
        ∑ x ∈ A, |μn n x - μ x| := by
    calc
      (∑ x ∈ A, μ x) - (∑ x ∈ A, μn n x) =
          -∑ x ∈ A, (μn n x - μ x) := by rw [Finset.sum_sub_distrib]; ring
      _ ≤ |∑ x ∈ A, (μn n x - μ x)| := neg_le_abs _
      _ ≤ ∑ x ∈ A, |μn n x - μ x| :=
        Finset.abs_sum_le_sum_abs (fun x => μn n x - μ x) A
  have htailn_le :
      (∑' x : (Aᶜ : Set α), μn n x) ≤
        (∑ x ∈ A, |μn n x - μ x|) + ∑' x : (Aᶜ : Set α), μ x := by
    linarith
  have htotal_bound :
      (∑' x, d x) ≤ 2 * (∑ x ∈ A, |μn n x - μ x|) +
        2 * (∑' x : (Aᶜ : Set α), μ x) := by
    rw [← hsplit]
    calc
      (∑ x ∈ A, d x) + (∑' x : (Aᶜ : Set α), d x) ≤
          (∑ x ∈ A, |μn n x - μ x|) +
            ((∑ x ∈ A, |μn n x - μ x|) +
              2 * (∑' x : (Aᶜ : Set α), μ x)) := by
                exact add_le_add (by rfl) (by linarith [htail_abs_le, htailn_le])
      _ = 2 * (∑ x ∈ A, |μn n x - μ x|) +
          2 * (∑' x : (Aᶜ : Set α), μ x) := by ring
  have htotal_lt : (∑' x, d x) < 2 * ε := by
    have := htotal_bound
    have htail := htailμ
    nlinarith
  have htv_nonneg : 0 ≤ countableTotalVariation (μn n) μ := by
    unfold countableTotalVariation
    positivity
  have htv_lt : countableTotalVariation (μn n) μ < ε := by
    unfold countableTotalVariation
    nlinarith
  simpa [Real.dist_eq, abs_of_nonneg htv_nonneg] using htv_lt

end

