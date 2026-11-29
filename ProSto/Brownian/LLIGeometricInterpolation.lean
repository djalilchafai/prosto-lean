import ProSto.Brownian.LLIGeometricBorelCantelli

/-! Deterministic geometric interpolation in the source LIL upper proof.
The log-log factor increases when time decreases; the lost square-root
factor is precisely sqrt θ. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma lli_scale_geometric_interval_compare (θ r s : ℝ≥0)
    (hθ : 0 < θ) (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s)
    (hlo : θ*r ≤ s) (hhi : s ≤ r)
    (hl : 0 < Real.log (Real.log (1/(r : ℝ)))) :
    0 < lliSmallTimeScale s ∧
      Real.sqrt (θ : ℝ)*lliSmallTimeScale r ≤ lliSmallTimeScale s := by
  have hrpos : (0 : ℝ) < r := hr
  have hspos : (0 : ℝ) < s := hs
  have hlogr : 0 < Real.log (1/(r : ℝ)) :=
    Real.log_pos ((one_lt_div hrpos).mpr (by exact_mod_cast hr1))
  have hinv : 1/(r : ℝ) ≤ 1/(s : ℝ) :=
    one_div_le_one_div_of_le hspos (by exact_mod_cast hhi)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1/(r : ℝ)) hinv
  have hll := Real.log_le_log hlogr hlog
  have hls : 0 < Real.log (Real.log (1/(s : ℝ))) := hl.trans_le hll
  have hsp : 0 < lliSmallTimeScale s := by
    unfold lliSmallTimeScale
    apply Real.sqrt_pos.mpr
    positivity
  have hsq_r : (lliSmallTimeScale r)^2 = 2*(r : ℝ)*Real.log (Real.log (1/(r : ℝ))) :=
    Real.sq_sqrt (by positivity)
  have hsq_s : (lliSmallTimeScale s)^2 = 2*(s : ℝ)*Real.log (Real.log (1/(s : ℝ))) :=
    Real.sq_sqrt (by positivity)
  have hlo' : (θ : ℝ)*(r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlo
  have hprod := mul_le_mul_of_nonneg_right hlo' hl.le
  have hprod' := mul_le_mul_of_nonneg_left hll (show (0 : ℝ) ≤ s from s.property)
  have hθsq : (Real.sqrt (θ : ℝ))^2 = (θ : ℝ) := Real.sq_sqrt (show (0 : ℝ) ≤ θ from hθ.le)
  have hsq : (Real.sqrt (θ : ℝ)*lliSmallTimeScale r)^2 ≤ (lliSmallTimeScale s)^2 := by
    rw [mul_pow, hθsq, hsq_r, hsq_s]
    nlinarith
  have hnonneg : 0 ≤ Real.sqrt (θ : ℝ)*lliSmallTimeScale r :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hsp, by nlinarith⟩

/-- The fixed-(θ,δ) upper bound holds in an actual punctured neighborhood
of zero, with no continuum-time bound assumed. -/
theorem lli_geometric_neighborhood_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0, 0 < s → s ≤ ε →
      B s ω / lliSmallTimeScale s ≤ (2+δ)/(2*Real.sqrt (θ : ℝ)) := by
  filter_upwards [lli_geometric_horizon_upper P B hB hm θ hθ hθ1 δ hδ] with ω hω
  have hevent : ∀ᶠ n : ℕ in atTop,
      (∀ s : ℝ≥0, s ≤ θ^n → B s ω ≤ (2+δ)*lliSmallTimeScale (θ^n)/2) ∧
      0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) ∧ 1 ≤ n :=
    hω.and ((lli_geometric_log_eventually_pos θ hθ hθ1).and (eventually_ge_atTop 1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  refine ⟨θ^N, by positivity, ?_⟩
  intro s hs hsε
  have hs1 : s ≤ 1 := hsε.trans (pow_le_one₀ hθ.le hθ1.le)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one hs hs1 hθ hθ1
  have hnN : N ≤ n := by
    by_contra hnot
    have hn' : n+1 ≤ N := by omega
    have hp : θ^N ≤ θ^(n+1) := pow_le_pow_of_le_one hθ.le hθ1.le hn'
    exact (not_lt_of_ge (hsε.trans hp)) hnlo
  obtain ⟨hBound, hLog, hn1⟩ := hN n hnN
  have hnpos : 0 < n := by omega
  have hr1 : θ^n < 1 := pow_lt_one₀ hθ.le hθ1 hnpos.ne'
  have hr : 0 < θ^n := pow_pos hθ n
  have hl : 0 < Real.log (Real.log (1/((θ^n : ℝ≥0) : ℝ))) := by
    rw [lli_scale_geometric_log]
    exact hLog
  have hlo : θ*(θ^n) ≤ s := by simpa only [pow_succ, mul_comm] using hnlo.le
  have hcomp := lli_scale_geometric_interval_compare θ (θ^n) s hθ hr hr1 hs hlo hnhi hl
  have hcoef : 0 ≤ (2+δ)/(2*Real.sqrt (θ : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomp.2 hcoef
  have hsqrt : Real.sqrt (θ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (show (0 : ℝ) < θ from hθ)).ne'
  have heq : ((2+δ)/(2*Real.sqrt (θ : ℝ))) *
      (Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n)) = (2+δ)*lliSmallTimeScale (θ^n)/2 := by
    field_simp
  apply (div_le_iff₀ hcomp.1).mpr
  rw [heq] at hmul
  exact (hBound s hnhi).trans (by simpa only [mul_comm] using hmul)
end ProSto.Brownian
