import ProSto.Brownian.LLIBrownianExponentialMaximal
import Mathlib.Analysis.PSeries

/-! Source LLIMB, upper-bound geometric-grid Borel--Cantelli step.
The actual maximal estimate, logarithmic scale and summable p-series are
all derived; no eventual Brownian bound is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliSmallTimeScale (t : ℝ≥0) : ℝ :=
  Real.sqrt (2*(t : ℝ)*Real.log (Real.log (1/(t : ℝ))))

lemma lli_scale_geometric_log (θ : ℝ≥0) (n : ℕ) :
    Real.log (Real.log (1/((θ^n : ℝ≥0) : ℝ))) =
      Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) := by
  congr 1
  simp only [NNReal.coe_pow, one_div, Real.log_inv, Real.log_pow]
  ring

lemma lli_geometric_log_constant_pos (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 < Real.log (1/(θ : ℝ)) := by
  apply Real.log_pos
  apply (one_lt_div (show (0 : ℝ) < θ from hθ)).mpr
  exact_mod_cast hθ1

lemma lli_geometric_log_eventually_pos (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) := by
  have hC := lli_geometric_log_constant_pos θ hθ hθ1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.log (1/(θ : ℝ)))
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Real.log_pos
  apply (div_lt_iff₀ hC).mp
  exact hN.trans_le (by exact_mod_cast hn)

lemma lli_scale_geometric_sq (θ : ℝ≥0) (n : ℕ)
    (hl : 0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ)))) :
    (lliSmallTimeScale (θ^n))^2 =
      2*(((θ^n : ℝ≥0) : ℝ))*Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) := by
  unfold lliSmallTimeScale
  rw [lli_scale_geometric_log]
  exact Real.sq_sqrt (by positivity)

lemma lli_scale_geometric_pos (θ : ℝ≥0) (hθ : 0 < θ) (n : ℕ)
    (hl : 0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ)))) :
    0 < lliSmallTimeScale (θ^n) := by
  unfold lliSmallTimeScale
  rw [lli_scale_geometric_log]
  apply Real.sqrt_pos.mpr
  positivity

/-- Borel--Cantelli with an actual summable real comparison after a finite prefix. -/
lemma lli_ae_eventually_notMem_of_eventual_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Set Ω) (q : ℕ → ℝ) (hq : Summable q)
    (hbound : ∀ᶠ n in atTop, P (E n) ≤ ENNReal.ofReal (q n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have htail : Summable (fun n => q (n+N)) := (summable_nat_add_iff N).mpr hq
  have hsum : (∑' n : ℕ, P (E (n+N))) ≠ ∞ :=
    ne_top_of_le_ne_top htail.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum (fun n => hN _ (by omega)))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K,hK⟩ := eventually_atTop.mp hω
  apply eventually_atTop.mpr
  refine ⟨K+N, ?_⟩
  intro n hn
  have he : n-N+N = n := by omega
  simpa only [he] using hK (n-N) (by omega)

def lliGeometricBadEvent {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (δ : ℝ)
    (n : ℕ) : Set Ω :=
  {ω | lliSmallTimeScale (θ^n)/2 < pathSupremum
    (B := lliBrownianDrift B ((1+δ)*lliSmallTimeScale (θ^n)/((θ^n : ℝ≥0) : ℝ))) (θ^n) ω}

lemma lli_geometric_bad_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, P (lliGeometricBadEvent B θ δ n) ≤
      ENNReal.ofReal (((n : ℝ)*Real.log (1/(θ : ℝ))) ^ (-(1+δ))) := by
  filter_upwards [lli_geometric_log_eventually_pos θ hθ hθ1] with n hl
  let h := lliSmallTimeScale (θ^n)
  let r : ℝ := ((θ^n : ℝ≥0) : ℝ)
  have hh : 0 < h := lli_scale_geometric_pos θ hθ n hl
  have hr : 0 < r := by dsimp [r]; positivity
  have hα : 0 < (1+δ)*h/r := by positivity
  have hβ : 0 < h/2 := by positivity
  have hmax := lli_brownian_exponential_maximal P B hB hm ((1+δ)*h/r) (h/2) hα hβ (θ^n)
  have hsub : lliGeometricBadEvent B θ δ n ⊆
      {ω | h/2 ≤ pathSupremum (B := lliBrownianDrift B ((1+δ)*h/r)) (θ^n) ω} :=
    by
      intro ω hω
      change h/2 < pathSupremum (B := lliBrownianDrift B ((1+δ)*h/r)) (θ^n) ω at hω
      exact hω.le
  apply (measure_mono hsub).trans
  apply hmax.trans_eq
  congr 1
  have hs := lli_scale_geometric_sq θ n hl
  have hprod : -((1+δ)*h/r)*(h/2) = Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) * (-(1+δ)) := by
    dsimp [h, r]
    simp only [NNReal.coe_pow] at hs ⊢
    field_simp
    nlinarith [hs]
  have hn : n ≠ 0 := by
    intro he
    simp only [he, Nat.cast_zero, zero_mul, Real.log_zero, lt_self_iff_false] at hl
  have hC := lli_geometric_log_constant_pos θ hθ hθ1
  have hbase : 0 < (n : ℝ)*Real.log (1/(θ : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hC
  rw [hprod, Real.rpow_def_of_pos hbase]
/-- The source p-series is summable for each fixed geometric ratio and δ>0. -/
lemma lli_geometric_comparison_summable (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => ((n : ℝ)*Real.log (1/(θ : ℝ))) ^ (-(1+δ))) := by
  have hC := lli_geometric_log_constant_pos θ hθ hθ1
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(1+δ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hm := hs.mul_right (Real.log (1/(θ : ℝ)) ^ (-(1+δ)))
  convert hm using 1
  funext n
  exact Real.mul_rpow (Nat.cast_nonneg n) hC.le

/-- Borel--Cantelli applied to the actual source bad events. -/
theorem lli_geometric_bad_eventually {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ lliGeometricBadEvent B θ δ n :=
  lli_ae_eventually_notMem_of_eventual_bound P (lliGeometricBadEvent B θ δ)
    (fun n => ((n : ℝ)*Real.log (1/(θ : ℝ))) ^ (-(1+δ)))
    (lli_geometric_comparison_summable θ hθ hθ1 δ hδ)
    (lli_geometric_bad_probability P B hB hm θ hθ hθ1 δ hδ)

/-- The first actual pathwise upper bound in the source LIL proof:
all times s≤θⁿ are controlled by (2+δ)h(θⁿ)/2 eventually. -/
theorem lli_geometric_horizon_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ≥0, s ≤ θ^n →
      B s ω ≤ (2+δ)*lliSmallTimeScale (θ^n)/2 := by
  filter_upwards [lli_geometric_bad_eventually P B hB hm θ hθ hθ1 δ hδ,
    hB.cont] with ω hω hc
  filter_upwards [hω, lli_geometric_log_eventually_pos θ hθ hθ1] with n hn hl
  let h := lliSmallTimeScale (θ^n)
  let r : ℝ := ((θ^n : ℝ≥0) : ℝ)
  let α := (1+δ)*h/r
  have hh : 0 < h := lli_scale_geometric_pos θ hθ n hl
  have hr : 0 < r := by dsimp [r]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hYc : Continuous (fun s => lliBrownianDrift B α s ω) := by
    unfold lliBrownianDrift
    fun_prop
  have hcompact : IsCompact ((fun s => lliBrownianDrift B α s ω) '' Icc (0 : ℝ≥0) (θ^n)) :=
    isCompact_Icc.image hYc
  have hsup : pathSupremum (B := lliBrownianDrift B α) (θ^n) ω ≤ h/2 :=
    le_of_not_gt hn
  intro s hs
  have hv : lliBrownianDrift B α s ω ≤ pathSupremum (B := lliBrownianDrift B α) (θ^n) ω :=
    le_csSup hcompact.bddAbove ⟨s, ⟨zero_le,hs⟩, rfl⟩
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hmul : (α/2)*(s : ℝ) ≤ (1+δ)*h/2 := by
    calc
      (α/2)*(s : ℝ) ≤ (α/2)*r := mul_le_mul_of_nonneg_left hsr (by positivity)
      _ = (1+δ)*h/2 := by dsimp [α]; field_simp
  change B s ω - (α/2)*(s : ℝ) ≤ _ at hv
  nlinarith [hv.trans hsup]

end ProSto.Brownian
