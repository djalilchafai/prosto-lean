import ProSto.Basics.StableLevyJ1BoundaryKnotAlignment

/-! Genuine finite-jump J1 convergence with a preserved terminal jump.
Prelimit ordering and positivity are derived from pointwise knot limits;
the terminal condition explicitly prevents moving that jump inward. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

private theorem stableLevy_boundary_edist_sum_tendsto {ι E : Type*} [Fintype ι] [PseudoEMetricSpace E]
    (x : ι → ℕ → E) (y : ι → E) (h : ∀ i,Tendsto (x i) atTop (𝓝 (y i))) :
    Tendsto (fun n => ∑ i,edist (x i n) (y i)) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun n => edist (x i n) (y i)) atTop (𝓝 0) := by
    simpa only [edist_self] using (h i).edist (tendsto_const_nhds (x := y i))
  have hh := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hi i)
  simpa only [Finset.sum_const_zero] using hh

theorem stableLevyJ1FiniteJumpPath_boundary_tendsto (k : ℕ)
    (u : Fin k → StableLevyJ1Time) (z : Fin k → ℝ)
    (v : ℕ → Fin k → StableLevyJ1Time) (w : ℕ → Fin k → ℝ)
    (hu : StrictMono u) (hup : ∀ i,0 < u i)
    (hend : ∀ᶠ n in atTop,∀ i,u i = 1 ↔ v n i = 1)
    (hv : ∀ i,Tendsto (fun n => v n i) atTop (𝓝 (u i)))
    (hw : ∀ i,Tendsto (fun n => w n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => stableLevyJ1FiniteJumpPath (v n) (w n)) atTop (𝓝 (stableLevyJ1FiniteJumpPath u z)) := by
  classical
  let A := Finset.univ.filter (fun i : Fin k => u i < 1)
  let O := A.orderIsoOfFin rfl
  have he : ∀ᶠ n in atTop,∀ i,0 < v n i := Filter.eventually_all.mpr (fun i => (tendsto_order.mp (hv i)).1 0 (hup i))
  have hpair (i j : Fin k) : ∀ᶠ n in atTop,i < j → v n i < v n j := by
    by_cases hij : i < j
    · exact ((hv i).eventually_lt (hv j) (hu hij)).mono (fun n hn _ => hn)
    · exact Eventually.of_forall (fun _ hh => False.elim (hij hh))
  have ho : ∀ᶠ n in atTop,StrictMono (v n) := by
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpair i))] with n hn
    exact fun i j hij => hn i j hij
  have ht : Tendsto (fun n => ∑ j : Fin A.card,edist (u (O j).val) (v n (O j).val)) atTop (𝓝 0) := by
    simpa only [edist_comm] using stableLevy_boundary_edist_sum_tendsto (fun j n => v n (O j).val) (fun j => u (O j).val) (fun j => hv (O j).val)
  have hm := stableLevy_boundary_edist_sum_tendsto (fun i n => w n i) z hw
  have hκ : (3 : ℝ≥0∞)^A.card ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have htc : Tendsto (fun n => (3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,edist (u (O j).val) (v n (O j).val)) atTop (𝓝 0) := by
    simpa only [MulZeroClass.mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hκ)
  have hmax : Tendsto (fun n => max ((3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,edist (u (O j).val) (v n (O j).val))
      (∑ i,edist (w n i) (z i))) atTop (𝓝 0) := by simpa only [max_self] using htc.max hm
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,ho,hend,(tendsto_order.mp hmax).2 ε hε] with n hn ho hnEnd hnε
  exact (stableLevyJ1FiniteJumpPath_boundary_edist_bound k u (v n) z (w n) hu ho hup hn hnEnd).trans_lt hnε

end ProSto.Basics
