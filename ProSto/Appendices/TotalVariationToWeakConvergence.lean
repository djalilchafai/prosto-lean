import ProSto.Appendices.TotalVariationSetSupremum

/-!
# Total variation convergence implies convergence against bounded tests

Source: `ch-appendices.tex`, Lemma `vtcvl`, implication (iii)⇒(i), proof
lines 126–129. The proof uses the functional variation bound from `vt`:
pairing with a bounded function is bounded by its supremum norm times the
`ℓ¹` difference, and item (iii) identifies that difference with twice the
set-supremum total variation.
-/

open Filter Topology

namespace ProSto.Appendices

noncomputable section

private theorem summable_mul_bounded_test {α : Type*}
    (d f : α → ℝ) (hd : Summable d) {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    Summable (fun x => d x * f x) := by
  apply Summable.of_norm_bounded (hd.abs.mul_left C)
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |d x| * |f x| ≤ |d x| * C :=
      mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = C * |d x| := by ring

private theorem abs_pairing_difference_le {α : Type*}
    (μ ν f : α → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    |countablePairing μ f - countablePairing ν f| ≤
      C * (∑' x, |μ x - ν x|) := by
  let d : α → ℝ := fun x => μ x - ν x
  have hd : Summable d := hμ.summable.sub hν.summable
  have hμf : Summable (fun x => μ x * f x) :=
    summable_mul_bounded_test μ f hμ.summable hC hf
  have hνf : Summable (fun x => ν x * f x) :=
    summable_mul_bounded_test ν f hν.summable hC hf
  have hdf : Summable (fun x => d x * f x) :=
    summable_mul_bounded_test d f hd hC hf
  have hpair : countablePairing μ f - countablePairing ν f =
      ∑' x, d x * f x := by
    have hsum : (∑' x, d x * f x) =
        ∑' x, (μ x * f x - ν x * f x) := by
      apply tsum_congr
      intro x
      dsimp [d]
      ring
    unfold countablePairing
    rw [hsum, Summable.tsum_sub hμf hνf]
  rw [hpair]
  calc
    |∑' x, d x * f x| ≤ ∑' x, |d x * f x| := by
      have hpos : (∑' x, d x * f x) ≤ ∑' x, |d x * f x| :=
        Summable.tsum_le_tsum (fun x => le_abs_self _) hdf hdf.abs
      have hneg : -(∑' x, d x * f x) ≤ ∑' x, |d x * f x| := by
        calc
          -(∑' x, d x * f x) = ∑' x, -(d x * f x) := by rw [tsum_neg]
          _ ≤ ∑' x, |d x * f x| :=
            Summable.tsum_le_tsum (fun x => neg_le_abs _) hdf.neg hdf.abs
      exact abs_le.mpr ⟨by simpa using neg_le_neg hneg, hpos⟩
    _ ≤ ∑' x, (C * |d x|) :=
      Summable.tsum_le_tsum
        (fun x => by
          rw [abs_mul]
          calc
            |d x| * |f x| ≤ |d x| * C :=
              mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
            _ = C * |d x| := by ring)
        hdf.abs (hd.abs.mul_left C)
    _ = C * (∑' x, |d x|) := by rw [tsum_mul_left]

/-- If the set-supremum total variation tends to zero, then integrals against
every bounded real-valued test function converge. On a countable discrete
space, the integrals are the corresponding countable pairings. -/
theorem setSupTotalVariation_tendsto_zero_implies_boundedPairing_tendsto
    {α : Type*} [Countable α]
    (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hμ : HasSum μ 1)
    (hμn : ∀ n, HasSum (μn n) 1)
    (hTV : Tendsto (fun n => setSupTotalVariation (μn n) μ)
      atTop (𝓝 0))
    (f : α → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => countablePairing (μn n) f) atTop
      (𝓝 (countablePairing μ f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := 2 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hTVeventually : ∀ᶠ n in atTop,
      dist (setSupTotalVariation (μn n) μ) 0 < ε / (K + 1) :=
    hTV.eventually (Metric.ball_mem_nhds 0 (by positivity))
  filter_upwards [hTVeventually] with n hclose
  have htv_eq := setSupTotalVariation_eq_countableTotalVariation
    (μn n) μ (hμn n) hμ
  have hclose' : |setSupTotalVariation (μn n) μ| < ε / (K + 1) := by
    simpa [Real.dist_eq] using hclose
  have hvariation_nonneg : 0 ≤ setSupTotalVariation (μn n) μ := by
    rw [htv_eq]
    unfold countableTotalVariation
    exact div_nonneg (tsum_nonneg fun x => abs_nonneg (μn n x - μ x))
      (by norm_num)
  have hclose_nonneg :
      setSupTotalVariation (μn n) μ < ε / (K + 1) := by
    rw [abs_of_nonneg hvariation_nonneg] at hclose'
    exact hclose'
  have hl1 : (∑' x, |μn n x - μ x|) =
      2 * setSupTotalVariation (μn n) μ := by
    calc
      (∑' x, |μn n x - μ x|) =
          2 * countableTotalVariation (μn n) μ := by
            unfold countableTotalVariation
            ring
      _ = 2 * setSupTotalVariation (μn n) μ := by rw [htv_eq]
  have hpair := abs_pairing_difference_le (μn n) μ f (hμn n) hμ hC hf
  have hpair' :
      |countablePairing (μn n) f - countablePairing μ f| < ε := by
    rw [hl1] at hpair
    calc
      |countablePairing (μn n) f - countablePairing μ f| ≤
          K * setSupTotalVariation (μn n) μ := by
            calc
              _ ≤ C * (2 * setSupTotalVariation (μn n) μ) := hpair
              _ = K * setSupTotalVariation (μn n) μ := by dsimp [K]; ring
      _ < ε := by
        have hratio : K / (K + 1) < 1 := by
          apply (div_lt_iff₀ (by positivity : 0 < K + 1)).2
          nlinarith
        have hproduct : K * (ε / (K + 1)) < ε := by
          calc
            K * (ε / (K + 1)) = ε * (K / (K + 1)) := by
              field_simp
            _ < ε * 1 := mul_lt_mul_of_pos_left hratio hε
            _ = ε := by ring
        calc
          K * setSupTotalVariation (μn n) μ ≤
              K * (ε / (K + 1)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hclose_nonneg) hK
          _ < ε := hproduct
  simpa [Real.dist_eq] using hpair'

end
end ProSto.Appendices
