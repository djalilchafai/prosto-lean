import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Deterministic common indices for countably many actual Lp limits.
The indices tend to infinity and enforce simultaneous finite-horizon errors;
no diagonal or almost-sure approximation contract is supplied. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_countableLp_diagonal_indices {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : ℕ → Type*) [∀ T, NormedAddCommGroup (E T)]
    (f : ∀ T : ℕ, ℕ → Lp (E T) 2 P) (Z : ∀ T : ℕ, Lp (E T) 2 P)
    (hlim : ∀ T, Tendsto (f T) atTop (𝓝 (Z T))) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧ ∀ k T : ℕ, T ≤ k →
      ‖f T (u k)-Z T‖ ≤ (1/2 : ℝ)^(2*k) := by
  have hclose (k T : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖f T n-Z T‖ ≤ (1/2 : ℝ)^(2*k) := by
    have hn := ((hlim T).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => Z T) atTop (𝓝 (Z T)))).norm
    have hn0 : Tendsto (fun n => ‖f T n-Z T‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using hn
    exact eventually_atTop.mp ((hn0.eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < (1/2 : ℝ)^(2*k)))).mono (fun n hn => hn.le))
  choose cutoff hCut using hclose
  let u : ℕ → ℕ := fun k => max k (∑ T ∈ Finset.range (k+1), cutoff k T)
  refine ⟨u,fun k => le_max_left _ _,?_⟩
  intro k T hTk
  apply hCut k T (u k)
  exact (Finset.single_le_sum (fun j hj => Nat.zero_le (cutoff k j))
    (Finset.mem_range.mpr (by omega : T < k+1))).trans (le_max_right _ _)

lemma continuousLocal_indices_ge_tendsto {u : ℕ → ℕ} (hu : ∀ k, k ≤ u k) :
    Tendsto u atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hk.trans (hu k)

end
end ProSto.Martingales
