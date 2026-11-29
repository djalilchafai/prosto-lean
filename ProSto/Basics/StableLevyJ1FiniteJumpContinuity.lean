import ProSto.Basics.StableLevyJ1FiniteJumpPaths
import Mathlib.Topology.Sequences

/-! Actual finite marked-jump paths converge in J1 when their distinct
interior jump times and marks converge. Ordering/interiority of prelimit
times is derived eventually from the target times, not assumed as an
extra sequence contract. Empty finite jump vectors are included. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

private theorem stableLevy_finite_edist_sum_tendsto {ι E : Type*} [Fintype ι] [PseudoEMetricSpace E]
    (x : ι → ℕ → E) (y : ι → E) (h : ∀ i, Tendsto (x i) atTop (𝓝 (y i))) :
    Tendsto (fun n => ∑ i, edist (x i n) (y i)) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun n => edist (x i n) (y i)) atTop (𝓝 0) := by
    simpa only [edist_self] using (h i).edist (tendsto_const_nhds (x := y i))
  have ht : Tendsto (fun n => ∑ i, edist (x i n) (y i)) atTop (𝓝 (∑ _i : ι, (0 : ℝ≥0∞))) :=
    tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hi i)
  have hz : (∑ _i : ι, (0 : ℝ≥0∞)) = 0 := Finset.sum_eq_zero (fun _ _ => rfl)
  rwa [hz] at ht

theorem stableLevyJ1FiniteJumpPath_tendsto (k : ℕ)
    (u : Fin k → StableLevyJ1Time) (z : Fin k → ℝ)
    (v : ℕ → Fin k → StableLevyJ1Time) (w : ℕ → Fin k → ℝ)
    (hu : StrictMono u) (hue : ∀ i, 0 < u i ∧ u i < 1)
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (u i)))
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => stableLevyJ1FiniteJumpPath (v n) (w n)) atTop (𝓝 (stableLevyJ1FiniteJumpPath u z)) := by
  have he : ∀ᶠ n in atTop, ∀ i, 0 < v n i ∧ v n i < 1 := Filter.eventually_all.mpr
    (fun i => ((tendsto_order.mp (hv i)).1 0 (hue i).1).and ((tendsto_order.mp (hv i)).2 1 (hue i).2))
  have hpair (i j : Fin k) : ∀ᶠ n in atTop, i < j → v n i < v n j := by
    by_cases hij : i < j
    · exact ((hv i).eventually_lt (hv j) (hu hij)).mono (fun n hn _ => hn)
    · exact Eventually.of_forall (fun _ h => False.elim (hij h))
  have ho : ∀ᶠ n in atTop, StrictMono (v n) := by
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpair i))] with n hn
    exact fun i j hij => hn i j hij
  have ht : Tendsto (fun n => ∑ i, edist (u i) (v n i)) atTop (𝓝 0) := by
    simpa only [edist_comm] using stableLevy_finite_edist_sum_tendsto (fun i n => v n i) u hv
  have hm := stableLevy_finite_edist_sum_tendsto (fun i n => w n i) z hw
  have hκ : (3 : ℝ≥0∞)^k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have htc : Tendsto (fun n => (3 : ℝ≥0∞)^k * ∑ i, edist (u i) (v n i)) atTop (𝓝 0) := by
    simpa only [MulZeroClass.mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hκ)
  have hmax : Tendsto (fun n => max ((3 : ℝ≥0∞)^k * ∑ i, edist (u i) (v n i))
      (∑ i, edist (w n i) (z i))) atTop (𝓝 0) := by simpa only [max_self] using htc.max hm
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,ho,(tendsto_order.mp hmax).2 ε hε] with n hn ho hnε
  exact (stableLevyJ1FiniteJumpPath_edist_bound k u (v n) z (w n) hu ho hue hn).trans_lt hnε

theorem stableLevyJ1FiniteJumpPath_continuousAt (k : ℕ) (u : Fin k → StableLevyJ1Time) (z : Fin k → ℝ)
    (hu : StrictMono u) (hue : ∀ i, 0 < u i ∧ u i < 1) :
    ContinuousAt (fun q : (Fin k → StableLevyJ1Time) × (Fin k → ℝ) => stableLevyJ1FiniteJumpPath q.1 q.2) (u,z) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro q hq
  change Tendsto (fun n => stableLevyJ1FiniteJumpPath (q n).1 (q n).2) atTop (𝓝 (stableLevyJ1FiniteJumpPath u z))
  exact stableLevyJ1FiniteJumpPath_tendsto k u z (fun n => (q n).1) (fun n => (q n).2) hu hue
    (fun i => (continuous_apply i).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hq))
    (fun i => (continuous_apply i).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq))

end ProSto.Basics
