import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed

/-! The printed metric for uniform convergence on compact time intervals. -/
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

variable {E : Type*} [MetricSpace E]

private abbrev window (n : ℕ) : Set ℝ≥0 := Icc 0 (n : ℝ≥0)

private def term (n : ℕ) (f g : C(ℝ≥0, E)) : ℝ :=
  (1/2 : ℝ)^n * min 1 (dist (f.restrict (window n)) (g.restrict (window n)))

def sourceWienerCompactDist (f g : C(ℝ≥0, E)) : ℝ := ∑' n, term n f g

private lemma term_nonneg (n : ℕ) (f g : C(ℝ≥0, E)) : 0 ≤ term n f g :=
  mul_nonneg (by positivity) (le_min zero_le_one dist_nonneg)

private lemma term_bound (n : ℕ) (f g : C(ℝ≥0, E)) : term n f g ≤ (1/2 : ℝ)^n := by
  simpa only [term, mul_one] using
    mul_le_mul_of_nonneg_left (min_le_left 1 (dist (f.restrict (window n)) (g.restrict (window n))))
      (by positivity : 0 ≤ (1/2 : ℝ)^n)

private lemma term_summable (f g : C(ℝ≥0, E)) : Summable (fun n => term n f g) :=
  Summable.of_nonneg_of_le (fun n => term_nonneg n f g) (fun n => term_bound n f g)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma term_le_dist (n : ℕ) (f g : C(ℝ≥0, E)) : term n f g ≤ sourceWienerCompactDist f g :=
  (term_summable f g).le_tsum n fun j _ => term_nonneg j f g

/-- The exact geometric-weight series is convergent and uses the supremum
of pointwise distances on the closed interval beginning at zero. -/
theorem source_wiener_compact_metric_series (f g : C(ℝ≥0, E)) :
    HasSum (fun n : ℕ => (1/2 : ℝ)^n *
      min 1 (⨆ t : Icc (0 : ℝ≥0) n, dist (f t) (g t))) (sourceWienerCompactDist f g) := by
  simpa only [sourceWienerCompactDist, term, ContinuousMap.dist_eq_iSup, ContinuousMap.restrict_apply] using
    (term_summable f g).hasSum

theorem source_wiener_compact_metric_axioms (f g h : C(ℝ≥0, E)) :
    0 ≤ sourceWienerCompactDist f g ∧
    (sourceWienerCompactDist f g = 0 ↔ f = g) ∧
    sourceWienerCompactDist f g = sourceWienerCompactDist g f ∧
    sourceWienerCompactDist f h ≤ sourceWienerCompactDist f g + sourceWienerCompactDist g h := by
  refine ⟨tsum_nonneg fun n => term_nonneg n f g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro he
    ext t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hz := (term_le_dist n f g).trans (le_of_eq he)
    have he' : term n f g = 0 := hz.antisymm (term_nonneg n f g)
    have hd : dist (f.restrict (window n)) (g.restrict (window n)) = 0 := by
      have hm : min 1 (dist (f.restrict (window n)) (g.restrict (window n))) = 0 :=
        (mul_eq_zero.mp he').resolve_left (by positivity)
      rcases min_cases 1 (dist (f.restrict (window n)) (g.restrict (window n))) with q | q
      · linarith [q.1]
      · linarith [q.1]
    exact congrArg (fun z : C(window n, E) => z ⟨t, zero_le, hn⟩) (dist_eq_zero.mp hd)
  · rintro rfl
    simp [sourceWienerCompactDist, term]
  · simp only [sourceWienerCompactDist, term, dist_comm]
  · simp only [sourceWienerCompactDist]
    rw [← (term_summable f g).tsum_add (term_summable g h)]
    apply Summable.tsum_le_tsum _ (term_summable f h) ((term_summable f g).add (term_summable g h))
    intro n
    dsimp only [term]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht := dist_triangle (f.restrict (window n)) (g.restrict (window n)) (h.restrict (window n))
    grind [dist_nonneg (x := f.restrict (window n)) (y := g.restrict (window n)),
      dist_nonneg (x := g.restrict (window n)) (y := h.restrict (window n))]

/-- Convergence in the displayed distance is exactly compact-open convergence,
for arbitrary filters. In particular the claim holds for the Euclidean norm
in every finite dimension. -/
theorem source_wiener_compact_metric_tendsto {ι : Type*} {l : Filter ι}
    (F : ι → C(ℝ≥0, E)) (f : C(ℝ≥0, E)) :
    Tendsto F l (𝓝 f) ↔ Tendsto (fun i => sourceWienerCompactDist (F i) f) l (𝓝 0) := by
  constructor
  · intro h
    have hc (n : ℕ) : Tendsto (fun i => term n (F i) f) l (𝓝 0) := by
      have hr := (ContinuousMap.continuous_restrict (window n)).continuousAt.tendsto.comp h
      have hd := tendsto_iff_dist_tendsto_zero.mp hr
      simpa [term] using (tendsto_const_nhds (x := (1/2 : ℝ)^n)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).min hd)
    have ht := tendsto_tsum_of_dominated_convergence
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
      hc (Eventually.of_forall fun i n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg n (F i) f)]
        exact term_bound n (F i) f)
    simpa [sourceWienerCompactDist] using ht
  · intro h
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    obtain ⟨T, hT⟩ := hK.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge T
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    have hw : 0 < (1/2 : ℝ)^n := by positivity
    filter_upwards [h.eventually_lt_const (mul_pos hw hδ)] with i hi
    have hl : min 1 (dist ((F i).restrict (window n)) (f.restrict (window n))) < δ :=
      lt_of_mul_lt_mul_left ((term_le_dist n (F i) f).trans_lt hi) hw.le
    have hd : dist ((F i).restrict (window n)) (f.restrict (window n)) < δ :=
      (min_lt_iff.mp hl).resolve_left (not_lt.mpr (min_le_right ε 1))
    intro t ht
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := (F i).restrict (window n))
      (g := f.restrict (window n)) ⟨t, zero_le, (hT ht).trans hn⟩).trans_lt
      (hd.trans_le (min_le_left ε 1))

/-- The series defines a metric whose induced topology equals the existing
compact-open topology on paths. -/
theorem source_wiener_compact_metric_space (E : Type*) [MetricSpace E] :
    ∃ m : MetricSpace C(ℝ≥0, E), m.dist = sourceWienerCompactDist ∧
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace C(ℝ≥0, E)) := by
  let m : MetricSpace C(ℝ≥0, E) :=
    { dist := sourceWienerCompactDist
      dist_self := fun f => (source_wiener_compact_metric_axioms f f f).2.1.mpr rfl
      dist_comm := fun f g => (source_wiener_compact_metric_axioms f g g).2.2.1
      dist_triangle := fun f g h => (source_wiener_compact_metric_axioms f g h).2.2.2
      eq_of_dist_eq_zero := fun {f g} => (source_wiener_compact_metric_axioms f g g).2.1.mp }
  refine ⟨m, rfl, TopologicalSpace.ext_nhds fun f => ?_⟩
  have h (l : Filter C(ℝ≥0, E)) :
      Tendsto id l (@nhds _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace f) ↔ Tendsto id l (𝓝 f) :=
    (@tendsto_iff_dist_tendsto_zero _ _ m.toPseudoMetricSpace id l f).trans
      (source_wiener_compact_metric_tendsto id f).symm
  exact le_antisymm (tendsto_id'.mp ((h _).mp tendsto_id))
    (tendsto_id'.mp ((h _).mpr tendsto_id))

theorem source_wiener_euclidean_metric_formula {d : ℕ}
    (f g : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    sourceWienerCompactDist f g =
      ∑' n : ℕ, (1/2 : ℝ)^n * min 1 (⨆ t : Icc (0 : ℝ≥0) n, ‖f t - g t‖) := by
  simpa only [dist_eq_norm] using (source_wiener_compact_metric_series f g).tsum_eq.symm

end ProSto.Brownian
