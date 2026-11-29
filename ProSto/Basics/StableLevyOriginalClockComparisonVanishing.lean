import ProSto.Basics.StableLevyOriginalClockComparisonProbability
import ProSto.Basics.StableLevyOriginalRareCountUniformBound

/-! The actual J1 clock-comparison error vanishes in probability on the
independently augmented original space. The finite count cutoff, clock
accuracy and terminal-window width are chosen from the original tail
rate and derived compensation limit. No clock or path approximation
contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

set_option maxHeartbeats 800000 in
theorem stableLevy_original_clock_comparison_probability_small {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T)
    (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n)
      {ω | r < dist (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω)
        (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω.2)} ≤ ENNReal.ofReal η := by
  let L := ε^(-α)
  have hL : 0 < L := rpow_pos_of_pos hε _
  let b := stableLevyLargeJumpRate α ε*stableLevyLargeJumpDrift α p ε
  let C := (|b|+1)*(T : ℝ)
  have hCpos : 0 < C := by dsimp only [C];positivity
  have hb := (stableLevyOriginalLargeMean_scaled_limit μ h a ha ε hε).abs
  have hcbound : ∀ᶠ n : ℕ in atTop,|-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ)| ≤ C := by
    filter_upwards [(tendsto_order.mp hb).2 (|b|+1) (by dsimp only [b];linarith)] with n hn
    rw [show -(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ) =
      -((n : ℝ)*stableLevyOriginalLargeMean μ a ε n)*(T : ℝ) by ring,
      abs_mul,abs_neg]
    have heT : |(T : ℝ)| = (T : ℝ) := abs_of_nonneg T.property
    rw [heT]
    exact mul_le_mul_of_nonneg_right hn.le T.property
  let B := ((T : ℝ)+1+1)*(L+1)
  have hB : 0 < B := by dsimp only [B];positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1 : ℝ) (3*B/η))
  have hM1 : (1 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hMpos : 0 < M := Nat.cast_pos.mp (lt_trans (by norm_num) hM1)
  have hMerror : B/(M : ℝ) ≤ η/3 := by
    have hh := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hM)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hMpos)).mpr
    nlinarith
  let D := (1+C)*(3 : ℝ)^M*(M : ℝ)/(T : ℝ)
  have hD : 0 < D := by dsimp only [D];positivity
  let δ := min (1/2 : ℝ) (min (η/(18*(L+1))) (r/(2*D)))
  have hδ : 0 < δ := by dsimp only [δ];positivity
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδsmall : δ ≤ η/(18*(L+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r/(2*D) := (min_le_right _ _).trans (min_le_right _ _)
  have hwindow : 3*(2*δ)*(L+1) ≤ η/3 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 18*(L+1))).mp hδsmall
    nlinarith
  have hbound : (1+C)*(3 : ℝ)^M*(M : ℝ)*(δ/(T : ℝ)) ≤ r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hδr
    have he : (1+C)*(3 : ℝ)^M*(M : ℝ)*(δ/(T : ℝ)) = D*δ := by dsimp only [D];ring
    rw [he]
    nlinarith [mul_pos hD hδ]
  have hc := ENNReal.tendsto_nhds_zero.mp (stableLevy_original_poisson_clock_probability_tendsto (T+1) δ hδ)
    (ENNReal.ofReal (η/3)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hw := stableLevy_original_boundary_window_probability P X hm μ hl h a ha ε hε T T.property (2*δ) (by positivity)
  have hcount := stableLevy_original_rare_count_uniform_bound P X hm μ hi hl h a ha ε hε (T+1) M hMpos
  have hcount' : ∀ᶠ n : ℕ in atTop,P {ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω} ≤
      ENNReal.ofReal (B/(M : ℝ)) := by
    simpa only [B,L,NNReal.coe_add,NNReal.coe_one] using hcount
  filter_upwards [hcbound,hc,hw,hcount',eventually_gt_atTop (0 : ℕ)] with n hnC hnclock hnwindow hncount hn0
  calc
    _ ≤ _ := stableLevyOriginal_clock_comparison_probability_bound P X hm μ a ε n hn0 T hT δ hδ hδ1 M C r hnC hbound
    _ ≤ ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3) := by
      exact add_le_add (add_le_add hnclock (hnwindow.trans (ENNReal.ofReal_le_ofReal hwindow)))
        (hncount.trans (ENNReal.ofReal_le_ofReal hMerror))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem stableLevy_original_clock_comparison_probability_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n)
      {ω | r < dist (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω)
        (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω.2)}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases ht : η = ⊤
  · exact Eventually.of_forall (fun _ => ht ▸ le_top)
  have hh := stableLevy_original_clock_comparison_probability_small P X hm μ hi hl h a ha ε hε T hT r η.toReal hr
    (ENNReal.toReal_pos hη.ne' ht)
  simpa only [ENNReal.ofReal_toReal ht] using hh

end ProSto.Basics
