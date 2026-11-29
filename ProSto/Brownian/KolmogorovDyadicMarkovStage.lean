import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! Source `kolcon` (1496–1530), the finite-edge Markov estimate at a single
dyadic level. This is a proof stage, not a continuity/modification theorem.
D is the actual array of increment norms and the hypothesis is their original
p-moment bound. No path regularity or eventual edge bound is assumed. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The finite-union/Markov argument used for consecutive dyadic increments. -/
theorem kolcon_finite_edge_markov
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    (D : I → Ω → ℝ≥0∞) (p : ℝ) (hp : 0 < p) (r : ℝ≥0∞)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (M : ℝ≥0∞)
    (hm : ∀ i, AEMeasurable (fun ω => D i ω ^ p) P)
    (hbound : ∀ i, (∫⁻ ω, D i ω ^ p ∂P) ≤ M) :
    P {ω | ∃ i, r ≤ D i ω} ≤ (Fintype.card I : ℝ≥0∞) * M / r^p := by
  have he : {ω | ∃ i, r ≤ D i ω} = ⋃ i, {ω | r^p ≤ D i ω^p} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, ENNReal.rpow_le_rpow_iff hp]
  rw [he]
  calc
    P (⋃ i, {ω | r^p ≤ D i ω^p}) ≤ ∑ i, P {ω | r^p ≤ D i ω^p} :=
      measure_iUnion_fintype_le P _
    _ ≤ ∑ _ : I, M / r^p := Finset.sum_le_sum (fun i _ =>
      (meas_ge_le_lintegral_div (hm i) (by positivity) (by finiteness)).trans
        (by gcongr; exact hbound i))
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

/-- The numerical power-of-two cancellation in the printed estimate. -/
theorem kolcon_dyadic_edge_markov
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (D : Fin (2^n) → Ω → ℝ≥0∞) (p ε γ : ℝ) (hp : 0 < p) (c : ℝ≥0∞)
    (hm : ∀ i, AEMeasurable (fun ω => D i ω ^ p) P)
    (hbound : ∀ i, (∫⁻ ω, D i ω ^ p ∂P) ≤ c*(2 : ℝ≥0∞)^(-(n : ℝ)*(1+ε))) :
    P {ω | ∃ i, (2 : ℝ≥0∞)^(-γ*n) ≤ D i ω} ≤
      c*(2 : ℝ≥0∞)^(-(n : ℝ)*(ε-γ*p)) := by
  have hh := kolcon_finite_edge_markov P D p hp ((2 : ℝ≥0∞)^(-γ*n))
    (by positivity) (by finiteness) _ hm hbound
  refine hh.trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, div_eq_mul_inv]
  rw [mul_left_comm ((2 : ℝ≥0∞)^(n : ℝ)) c,
    ← ENNReal.rpow_neg]
  rw [mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  congr 2
  ring

/-- Source Borel–Cantelli step: the edge estimate is derived at every level,
and its geometric sum is proved finite before obtaining the eventual bound. -/
theorem kolcon_dyadic_edges_eventually
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : (n : ℕ) → Fin (2^n) → Ω → ℝ≥0∞) (p ε γ : ℝ) (hp : 0 < p)
    (hgap : γ*p < ε) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ n i, AEMeasurable (fun ω => D n i ω ^ p) P)
    (hbound : ∀ n i, (∫⁻ ω, D n i ω ^ p ∂P) ≤ c*(2 : ℝ≥0∞)^(-(n : ℝ)*(1+ε))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i, D n i ω < (2 : ℝ≥0∞)^(-γ*n) := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ i, (2 : ℝ≥0∞)^(-γ*n) ≤ D n i ω}
  have hg : (2 : ℝ≥0∞)^(-(ε-γ*p)) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (n : ℕ) : (2 : ℝ≥0∞)^(-(n : ℝ)*(ε-γ*p)) =
      ((2 : ℝ≥0∞)^(-(ε-γ*p)))^n := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hsum : (∑' (n : ℕ), c*(2 : ℝ≥0∞)^(-(n : ℝ)*(ε-γ*p))) ≠ ∞ := by
    simp_rw [he]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hc (tsum_geometric_lt_top.mpr hg).ne
  have hAsum : (∑' n, P (A n)) ≠ ∞ := ne_top_of_le_ne_top hsum
    (ENNReal.tsum_le_tsum (fun n => kolcon_dyadic_edge_markov P n (D n) p ε γ hp c (hm n) (hbound n)))
  filter_upwards [ae_eventually_notMem hAsum] with ω hω
  filter_upwards [hω] with n hn
  simpa only [A, mem_ofPred_eq, not_exists, not_le] using hn

end ProSto.Brownian
