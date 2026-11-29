import ProSto.Brownian.SourceStrongLawGaussianRatio
import ProSto.Brownian.SourceSparseTimeCriterion

/-! Original-space Gaussian moment and Borel–Cantelli argument for a fixed
sequence of strictly positive times with summable reciprocals, French lines 924–932. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The displayed real-probability Markov bound, including its actual moment. -/
theorem IsFrenchSourceBrownian.sparseTime_markov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin 1 → ℝ}
    (hB : IsFrenchSourceBrownian 1 P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (t : ℝ≥0) (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) (p : ℝ) (hp : 1 ≤ p) :
    let Y := fun ω => B t ω 0 / (t : ℝ)
    P.real {ω | ε < |Y ω|} ≤ (∫ ω, |Y ω|^p ∂P)/ε^p ∧
    (∫ ω, |Y ω|^p ∂P)/ε^p = (standardGaussianAbsMoment p/ε^p)/(t : ℝ)^(p/2) := by
  let Y := fun ω => B t ω 0/(t : ℝ)
  have hpp : 0 < p := zero_lt_one.trans_le hp
  have hm := (hB.strongLaw_gaussian_ratio_moment h0 p hpp).2.2.2.2 t ht
  have hge := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun ω => Real.rpow_nonneg (abs_nonneg (Y ω)) p)) hm.1 (ε^p)
  refine ⟨?_, ?_⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hε p)).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) ?_)
      (Real.rpow_nonneg hε.le p)).trans hge
    intro ω hω
    exact Real.rpow_le_rpow hε.le (le_of_lt hω) hpp.le
  · rw [hm.2.2]
    ring

/-- On each fixed sparse sequence, the tails have finite sum, and the
actual measurable reciprocal-threshold intersection carries convergence. -/
theorem IsFrenchSourceBrownian.sparseTime_borelCantelli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin 1 → ℝ}
    (hB : IsFrenchSourceBrownian 1 P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (t : ℕ → ℝ≥0) (ht : ∀ n, 0 < t n) (hs : Summable (fun n => 1/(t n : ℝ))) :
    let Y := fun n ω => B (t n) ω 0 / (t n : ℝ)
    (∀ ε > 0, (∑' n : ℕ, P {ω | ε < |Y n ω|}) < ∞) ∧
    ∃ A : ℝ → Set Ω, (∀ ε > 0, MeasurableSet (A ε) ∧ P (A ε) = 1 ∧
      ∀ ω ∈ A ε, ∀ᶠ n in atTop, |Y n ω| ≤ ε) ∧
      let G := ⋂ m : ℕ, A (1 / ((m : ℝ)+1))
      MeasurableSet G ∧ P G = 1 ∧ ∀ ω ∈ G, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  classical
  let Y := fun n ω => B (t n) ω 0 / (t n : ℝ)
  have hsum (ε : ℝ) (hε : 0 < ε) : (∑' n : ℕ, P {ω | ε < |Y n ω|}) < ∞ := by
    let C := standardGaussianAbsMoment 2/ε^(2 : ℝ)
    have hbound (n : ℕ) : P {ω | ε < |Y n ω|} ≤ ENNReal.ofReal (C*(1/(t n : ℝ))) := by
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      have hm := hB.sparseTime_markov h0 (t n) (ht n) ε hε 2 (by norm_num)
      simpa only [C, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, mul_one_div] using
        hm.1.trans_eq hm.2
    exact (ENNReal.tsum_le_tsum hbound).trans_lt (hs.mul_left C).tsum_ofReal_ne_top.lt_top
  let A := fun ε : ℝ => {ω | ∀ᶠ n in atTop, |Y n ω| ≤ ε}
  have hspec (ε : ℝ) (hε : 0 < ε) : MeasurableSet (A ε) ∧ P (A ε) = 1 := by
    have heq : A ε = ⋃ N : ℕ, ⋂ n ≥ N, {ω | |Y n ω| ≤ ε} := by
      ext ω
      simp [A, eventually_atTop]
    have hm : MeasurableSet (A ε) := by
      rw [heq]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter
        fun _ => measurableSet_le (((measurable_pi_apply 0).comp (hB.measurable _)).div_const _).abs
          measurable_const
    refine ⟨hm, (mem_ae_iff_prob_eq_one hm).mp ?_⟩
    exact (ae_eventually_notMem (hsum ε hε).ne).mono fun ω hω => hω.mono fun _ hn => le_of_not_gt hn
  let e := fun r : ℕ => 1/((r : ℝ)+1)
  have he (r : ℕ) : 0 < e r := by dsimp [e]; positivity
  have hm := MeasurableSet.iInter fun r => (hspec (e r) (he r)).1
  refine ⟨hsum,A,fun ε hε => ⟨(hspec ε hε).1,(hspec ε hε).2,fun _ h => h⟩,
    hm, (mem_ae_iff_prob_eq_one hm).mp ?_, ?_⟩
  · apply (ae_all_iff.mpr (fun r => (mem_ae_iff_prob_eq_one (hspec (e r) (he r)).1).mpr
        (hspec (e r) (he r)).2)).mono
    exact fun ω hω => mem_iInter.mpr hω
  · intro ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mem_iInter.mp hω r : ω ∈ A (e r))
    exact ⟨N, fun n hn => by simpa only [Real.dist_eq, sub_zero] using (hN n hn).trans_lt hr⟩

end ProSto.Brownian
