import ProSto.Martingales.ContinuousLocalCompactDiagonalIndices
import ProSto.Martingales.ContinuousLocalLpTwoProbabilityBound
import Mathlib.Probability.BorelCantelli

/-! A genuine common almost-sure subsequence for countably many actual L2
limits, by deterministic finite-horizon diagonal indices, Markov and
Borel--Cantelli. The source wrapper supplies the L2 limits by construction;
no desired almost-sure or compact approximation is assumed. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Martingales
noncomputable section

private lemma continuousLocal_ae_eventually_not_of_eventual_bound {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω) (q : ℕ → ℝ)
    (hq : Summable q) (hb : ∀ᶠ k : ℕ in atTop, P (E k) ≤ ENNReal.ofReal (q k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ E k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hs : Summable (fun k => q (k+N)) := (summable_nat_add_iff N).2 hq
  have ht : (∑' k : ℕ, P (E (k+N))) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum (fun k => hN _ (by omega)))
  filter_upwards [ae_eventually_notMem ht] with ω hω
  obtain ⟨K,hK⟩ := eventually_atTop.mp hω
  apply eventually_atTop.mpr
  refine ⟨K+N,?_⟩
  intro k hk
  have he : k-N+N=k := by omega
  simpa only [he] using hK (k-N) (by omega)

private lemma continuousLocal_diagonal_error_ratio (k : ℕ) :
    (((1/2 : ℝ)^(2*k))/(1/2 : ℝ)^k)^2=(1/4 : ℝ)^k := by
  rw [pow_mul,← div_pow]
  norm_num
  rw [← pow_mul,Nat.mul_comm k 2,pow_mul]
  norm_num

 theorem continuousLocal_countableLp_ae_common_subsequence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Type*) [∀ T, NormedAddCommGroup (E T)]
    (f : ∀ T : ℕ, ℕ → Lp (E T) 2 P) (Z : ∀ T : ℕ, Lp (E T) 2 P)
    (hlim : ∀ T, Tendsto (f T) atTop (𝓝 (Z T))) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧
      ∀ᵐ ω ∂P, ∀ T : ℕ, Tendsto (fun k => (f T (u k) : Ω → E T) ω)
        atTop (𝓝 ((Z T : Ω → E T) ω)) := by
  obtain ⟨u,hu,hbound⟩ := continuousLocal_countableLp_diagonal_indices P E f Z hlim
  refine ⟨u,hu,ae_all_iff.2 (fun T => ?_)⟩
  let D (k : ℕ) : Lp (E T) 2 P := f T (u k)-Z T
  let B (k : ℕ) : Set Ω := {ω | ENNReal.ofReal ((1/2 : ℝ)^k) ≤ ‖(D k : Ω → E T) ω‖ₑ}
  have hb : ∀ᶠ k : ℕ in atTop, P (B k) ≤ ENNReal.ofReal ((1/4 : ℝ)^k) := by
    filter_upwards [eventually_ge_atTop T] with k hk
    have hh := continuousLocal_Lp_two_probability_bound P (D k) ((1/2 : ℝ)^k) ((1/2 : ℝ)^(2*k))
      (by positivity) (by positivity) (hbound k T hk)
    simpa only [continuousLocal_diagonal_error_ratio] using hh
  have hq : Summable (fun k : ℕ => (1/4 : ℝ)^k) := summable_geometric_of_norm_lt_one (by norm_num)
  have hbc := continuousLocal_ae_eventually_not_of_eventual_bound P B _ hq hb
  have hrep : ∀ᵐ ω ∂P, ∀ k : ℕ, (D k : Ω → E T) ω=
      (f T (u k) : Ω → E T) ω-(Z T : Ω → E T) ω := by
    apply ae_all_iff.2
    intro k
    filter_upwards [Lp.coeFn_sub (f T (u k)) (Z T)] with ω hω
    change ((f T (u k)-Z T : Lp (E T) 2 P) : Ω → E T) ω=_
    simpa only [Pi.sub_apply] using hω
  filter_upwards [hbc,hrep] with ω hω hr
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [hω,hgeo.eventually (eventually_lt_nhds hε)] with k hk hkr
  have he : ‖(D k : Ω → E T) ω‖ₑ < ENNReal.ofReal ((1/2 : ℝ)^k) := lt_of_not_ge hk
  have hn : ‖(D k : Ω → E T) ω‖ < (1/2 : ℝ)^k :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (by simpa only [ofReal_norm] using he)
  rw [hr k] at hn
  simpa only [dist_eq_norm] using hn.trans hkr

end
end ProSto.Martingales
