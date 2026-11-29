import ProSto.Brownian.KolmogorovDyadicGridMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The actual three inequalities of the dyadic Markov bound, its geometric summation
and the measurable full-probability Borel–Cantelli event, Brownian lines 1495–1522. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The actual norm of edge number i+1 at level n. -/
def kolmogorovEdgeNorm {Ω E : Type*} [NormedAddCommGroup E]
    (X : ℝ≥0 → Ω → E) (n : ℕ) (i : Fin (2^n)) (ω : Ω) :=
  ‖X (kolconDyadicTime n (i.val+1)) ω - X (kolconDyadicTime n i.val) ω‖

/-- The real-probability chain from the union through the sum of individual moments
and its exact simplified numerical upper bound, with all 2ⁿ actual edges. -/
theorem kolmogorov_dyadic_tail_chain {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε c γ : ℝ) (hp : 0 < p) (hM : ∀ s t : ℝ≥0,
      Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s : ℝ)-(t : ℝ)|^(1+ε)) (n : ℕ) :
    let D := kolmogorovEdgeNorm X n
    let r := (2 : ℝ)^(-γ*n)
    P.real {ω | ∃ i, r ≤ D i ω} ≤ ∑ i, P.real {ω | r ≤ D i ω} ∧
    (∑ i, P.real {ω | r ≤ D i ω}) ≤ ∑ i, (2 : ℝ)^(γ*p*n) * ∫ ω, D i ω^p ∂P ∧
    (∑ i, (2 : ℝ)^(γ*p*n) * ∫ ω, D i ω^p ∂P) ≤
      c*(2 : ℝ)^(n : ℕ)*(2 : ℝ)^(-(n : ℝ)*(1+ε)+γ*p*n) ∧
    c*(2 : ℝ)^(n : ℕ)*(2 : ℝ)^(-(n : ℝ)*(1+ε)+γ*p*n) =
      c*(2 : ℝ)^(-(n : ℝ)*(ε-γ*p)) := by
  let D := kolmogorovEdgeNorm X n
  let r := (2 : ℝ)^(-γ*n)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hr : 0 < r := Real.rpow_pos_of_pos htwo _
  have ht (i : Fin (2^n)) :
      |(kolconDyadicTime n (i.val+1) : ℝ) - (kolconDyadicTime n i.val : ℝ)| =
        (2 : ℝ)^(-(n : ℝ)) := by
    simp [kolconDyadicTime, ← sub_div, Real.rpow_neg htwo.le]
  have hm (i : Fin (2^n)) := hM (kolconDyadicTime n (i.val+1)) (kolconDyadicTime n i.val)
  have htail (i : Fin (2^n)) : P.real {ω | r ≤ D i ω} ≤
      (∫ ω, D i ω^p ∂P)/r^p := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
    rw [mul_comm]
    apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω => Real.rpow_nonneg (norm_nonneg _) p) (hm i).1 (r^p))
    apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.rpow_nonneg hr.le _)
    exact fun ω hω => Real.rpow_le_rpow hr.le hω hp.le
  have hscale : (r^p)⁻¹ = (2 : ℝ)^(γ*p*n) := by
    rw [show r = (2 : ℝ)^(-γ*n) by rfl, ← Real.rpow_mul htwo.le, ← Real.rpow_neg htwo.le]
    congr 1
    ring
  refine ⟨?_, Finset.sum_le_sum (fun i _ => (htail i).trans_eq ?_), ?_, ?_⟩
  · simpa only [ofPred_exists] using measureReal_iUnion_fintype_le (μ := P) (fun i => {ω | r ≤ D i ω})
  · rw [div_eq_mul_inv, hscale, mul_comm]
  · calc
      _ ≤ ∑ _i : Fin (2^n), (2 : ℝ)^(γ*p*n) * (c*(2 : ℝ)^(-(n:ℝ)*(1+ε))) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hm i).2.trans_eq (by rw [ht i, ← Real.rpow_mul htwo.le])
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.rpow_add htwo]
        ring
  · rw [← Real.rpow_natCast, mul_assoc, ← Real.rpow_add htwo]
    congr 2
    ring

/-- From an actual subcritical moment estimate, the bad-level probabilities sum to
a finite number, and a measurable full event controls all sufficiently fine levels. -/
theorem kolmogorov_source_summable_bad_levels {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε c γ : ℝ) (hp : 0 < p) (hγ : γ < ε/p) (hM : ∀ s t : ℝ≥0,
      Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s : ℝ)-(t : ℝ)|^(1+ε)) :
    let D := kolmogorovEdgeNorm X
    (∑' n : ℕ, P {ω | ∃ i, (2 : ℝ)^(-γ*n) ≤ D n i ω}) < ⊤ ∧
    ∃ A : Set Ω, MeasurableSet A ∧ P A = 1 ∧
      ∀ ω ∈ A, ∃ N : ℕ, ∀ n ≥ N, ∀ i, D n i ω ≤ (2 : ℝ)^(-γ*n) := by
  let bad (n : ℕ) := {ω | ∃ i, (2 : ℝ)^(-γ*n) ≤ kolmogorovEdgeNorm X n i ω}
  let q := (2 : ℝ)^(-(ε-γ*p))
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [(lt_div_iff₀ hp).mp hγ])
  have hb (n : ℕ) : P (bad n) ≤ ENNReal.ofReal (c*q^n) := by
    rw [← ofReal_measureReal (measure_ne_top P (bad n))]
    apply ENNReal.ofReal_le_ofReal
    have h := kolmogorov_dyadic_tail_chain P X p ε c γ hp hM n
    apply (h.1.trans (h.2.1.trans (h.2.2.1.trans_eq h.2.2.2))).trans_eq
    dsimp only [q]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 2
    ring
  have hsum := (ENNReal.tsum_le_tsum hb).trans_lt
    ((summable_geometric_of_lt_one hq₀ hq).mul_left c).tsum_ofReal_ne_top.lt_top
  have he := ae_eventually_notMem hsum.ne
  obtain ⟨B, hsub, hBm, hBz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  refine ⟨hsum, Bᶜ, hBm.compl, ?_, fun ω hω => ?_⟩
  · simp [measure_compl hBm (measure_ne_top P B), hBz]
  · have hw : ∀ᶠ n in atTop, ω ∉ bad n := by
      by_contra hn
      exact hω (hsub hn)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hw
    exact ⟨N, fun n hn i => le_of_not_ge (fun h => hN _ hn ⟨i,h⟩)⟩

end ProSto.Brownian
