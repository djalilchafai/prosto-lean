import ProSto.Brownian.SourceStrongLawIntervalDoob
import ProSto.Brownian.MBSLLNDyadicTimeCover
import Mathlib.Probability.BorelCantelli

/-! The Markov and Borel–Cantelli steps in the French Brownian strong-law
proof, with events formed from the actual uncountable-time suprema. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- Absolute supremum of the observations on the entire nth dyadic time block. -/
noncomputable def dyadicAbsSup {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : Icc ((2 : ℝ≥0)^n) (2^(n+1)), ENNReal.ofReal |Y t ω|

private theorem dyadicAbsSup_lt_event_eq {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω} =
    {ω | ENNReal.ofReal (ε^2) < intervalSquareSup Y (2^n) (2^(n+1)) ω} := by
  ext ω
  simp only [mem_ofPred_eq, dyadicAbsSup, intervalSquareSup, lt_iSup_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg ε)]
  apply exists_congr
  intro t
  rw [← sq_abs (Y t ω)]
  exact (sq_lt_sq₀ hε.le (abs_nonneg _)).symm

/-- Markov's bound keeps the source's strict absolute-threshold event and
the actual expected square supremum as its intermediate quantity. -/
theorem IsFrenchSourceBrownian.strongLaw_bad_block
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
    let M := ∫⁻ ω, intervalSquareSup Y (2^n) (2^(n+1)) ω ∂P
    P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω} ≤ M / ENNReal.ofReal (ε^2) ∧
    M / ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal (8/((2 : ℝ)^n * ε^2)) := by
  let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
  let S := intervalSquareSup Y (2^n) (2^(n+1))
  have ha : 0 < (2 : ℝ≥0)^n := by positivity
  have hab : (2 : ℝ≥0)^n < 2^(n+1) := by rw [pow_succ]; linarith
  have hm : AEMeasurable S P := (hB.strongLaw_interval_doob h0 _ _ ha hab).2.1
  have hε2 := sq_pos_of_pos hε
  constructor
  · rw [dyadicAbsSup_lt_event_eq _ n ε hε]
    exact (measure_mono (show {ω | ENNReal.ofReal (ε^2) < S ω} ⊆
      {ω | ENNReal.ofReal (ε^2) ≤ S ω} from by
        intro ω h
        change ENNReal.ofReal (ε^2) < S ω at h
        change ENNReal.ofReal (ε^2) ≤ S ω
        exact h.le)).trans
      (meas_ge_le_lintegral_div hm (ENNReal.ofReal_ne_zero_iff.mpr hε2) ENNReal.ofReal_ne_top)
  · refine (ENNReal.div_le_div_right (hB.strongLaw_dyadic_interval_doob h0 n) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hε2, div_div]

/-- The same strict exceedance probabilities have a finite sum for each ε>0. -/
theorem IsFrenchSourceBrownian.strongLaw_bad_block_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (ε : ℝ) (hε : 0 < ε) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
    (∑' n, P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω}) < ∞ := by
  let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
  have hb (n : ℕ) := hB.strongLaw_bad_block h0 n ε hε
  have hg (n : ℕ) : ENNReal.ofReal (8/((2 : ℝ)^n * ε^2)) =
      ENNReal.ofReal (8/ε^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8/ε^2)]
    congr 1
    rw [one_div_pow]
    ring
  have hsum : (∑' n, P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω}) ≤
      ENNReal.ofReal (8/ε^2) * 2 := by
    rw [← ENNReal.tsum_geometric_two, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => ((hb n).1.trans (hb n).2).trans_eq (hg n)
  exact hsum.trans_lt (by finiteness)

private theorem eventual_real_time_of_block_bound {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : ∀ n ≥ N, dyadicAbsSup Y n ω ≤ ENNReal.ofReal ε) :
    ∃ T : ℝ≥0, ∀ t ≥ T, |Y t ω| ≤ ε := by
  refine ⟨2^(N+1), fun t ht => ?_⟩
  obtain ⟨n, hlo, hhi⟩ := exists_dyadic_interval_cover t
    ((one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)).trans ht)
  have hn : N ≤ n := by
    by_contra! hn
    have hupper := hhi.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2)
      (show n+1 ≤ N by omega))
    have hstrict : (2 : ℝ≥0)^N < 2^(N+1) := by
      rw [pow_succ]
      have : 0 < (2 : ℝ≥0)^N := by positivity
      linarith
    exact hstrict.not_ge (ht.trans hupper)
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
  exact (le_iSup (fun u : Icc ((2 : ℝ≥0)^n) (2^(n+1)) => ENNReal.ofReal |Y u ω|)
    ⟨t, hlo, hhi⟩).trans (hN n hn)

/-- The proof's measurable full-measure Aε, their reciprocal countable
intersection, and the real-time limit on that very intersection. -/
theorem IsFrenchSourceBrownian.strongLaw_bad_block_borelCantelli
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
    ∃ A : ℝ → Set Ω,
      (∀ ε > 0, MeasurableSet (A ε) ∧ P (A ε) = 1 ∧ ∀ ω ∈ A ε,
        (∃ N : ℕ, ∀ n ≥ N, dyadicAbsSup Y n ω ≤ ENNReal.ofReal ε) ∧
        ∃ T : ℝ≥0, ∀ t ≥ T, |Y t ω| ≤ ε) ∧
      let G := ⋂ r : ℕ, A (1 / ((r : ℝ)+1))
      MeasurableSet G ∧ P G = 1 ∧ ∀ ω ∈ G, Tendsto (fun t => Y t ω) atTop (𝓝 0) := by
  classical
  let Y := fun t : ℝ≥0 => fun ω => B t ω 0 / (t : ℝ)
  have hgood (ε : ℝ) (hε : 0 < ε) :
      ∃ A : Set Ω, MeasurableSet A ∧ P A = 1 ∧ ∀ ω ∈ A,
        (∃ N : ℕ, ∀ n ≥ N, dyadicAbsSup Y n ω ≤ ENNReal.ofReal ε) ∧
        ∃ T : ℝ≥0, ∀ t ≥ T, |Y t ω| ≤ ε := by
    have he := ae_eventually_notMem (hB.strongLaw_bad_block_sum h0 ε hε).ne
    obtain ⟨D, hsub, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
    refine ⟨Dᶜ, hm.compl, (prob_compl_eq_one_iff hm).mpr hz, fun ω hω => ?_⟩
    have hev : ∀ᶠ n : ℕ in atTop, ω ∉ {w | ENNReal.ofReal ε < dyadicAbsSup Y n w} :=
      not_not.mp (fun h => hω (hsub h))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    have hsup : ∀ n ≥ N, dyadicAbsSup Y n ω ≤ ENNReal.ofReal ε :=
      fun n hn => le_of_not_gt (hN n hn)
    exact ⟨⟨N, hsup⟩, eventual_real_time_of_block_bound Y ω ε hε N hsup⟩
  let A : ℝ → Set Ω := fun ε => if h : 0 < ε then (hgood ε h).choose else univ
  have hA (ε : ℝ) (hε : 0 < ε) := (hgood ε hε).choose_spec
  have hspec (ε : ℝ) (hε : 0 < ε) :
      MeasurableSet (A ε) ∧ P (A ε) = 1 ∧ ∀ ω ∈ A ε,
        (∃ N : ℕ, ∀ n ≥ N, dyadicAbsSup Y n ω ≤ ENNReal.ofReal ε) ∧
        ∃ T : ℝ≥0, ∀ t ≥ T, |Y t ω| ≤ ε := by simpa [A,hε] using hA ε hε
  let e := fun r : ℕ => 1/((r : ℝ)+1)
  have he (r : ℕ) : 0 < e r := by dsimp [e]; positivity
  have hm := MeasurableSet.iInter fun r => (hspec (e r) (he r)).1
  refine ⟨A, hspec, hm, (mem_ae_iff_prob_eq_one hm).mp ?_, ?_⟩
  · have hh := ae_all_iff.mpr (fun r => (mem_ae_iff_prob_eq_one
        (hspec (e r) (he r)).1).mpr (hspec (e r) (he r)).2.1)
    exact hh.mono fun ω hω => mem_iInter.mpr hω
  · intro ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r, hr⟩ := exists_nat_gt (1/δ)
    have hlt : e r < δ := by
      have hh := one_div_lt_one_div_of_lt (by positivity : 0 < 1/δ)
        (lt_trans hr (show (r : ℝ) < (r : ℝ)+1 by linarith))
      simpa [e] using hh
    obtain ⟨T,hT⟩ := ((hspec (e r) (he r)).2.2 ω (mem_iInter.mp hω r)).2
    exact ⟨T, fun t ht => by simpa only [Real.dist_eq, sub_zero] using (hT t ht).trans_lt hlt⟩

end ProSto.Brownian
