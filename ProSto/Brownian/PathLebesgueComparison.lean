import Mathlib

/-! A precise comparison for the compact-open real path space. Every neighborhood
of zero controls the path only on a compact set of times. After that set, an
arbitrary translation at a single time leaves the controlling cylinder fixed. -/
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- No translation-invariant locally finite Borel measure can be positive on
all nonempty open sets of the compact-open path space. -/
theorem no_locally_finite_translation_invariant_open_positive_path_measure
    (μ : Measure C(ℝ≥0, ℝ)) [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure] :
    ¬ IsLocallyFiniteMeasure μ := by
  intro hfin
  obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds (0 : C(ℝ≥0, ℝ))
  have hb := (nhds_basis_uniformity (x := (0 : C(ℝ≥0, ℝ)))
    Metric.uniformity_basis_dist.compactConvergenceUniformity).mem_iff.mp hU
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hKU⟩ := hb
  let B := {w : C(ℝ≥0, ℝ) | MapsTo w K (Metric.ball (0 : ℝ) ε)}
  have hB : IsOpen B := ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball
  have hBU : B ⊆ U := fun w hw => hKU hw
  obtain ⟨R, hR⟩ := hK.bddAbove
  let T := R + 1
  let S := B ∩ (fun w : C(ℝ≥0, ℝ) => w T) ⁻¹' Ioo (-1 : ℝ) 1
  have hS : IsOpen S := hB.inter (isOpen_Ioo.preimage (by fun_prop))
  have hpos : 0 < μ S := hS.measure_pos μ ⟨0, fun _ _ => Metric.mem_ball_self hε, by norm_num⟩
  let shift (n : ℕ) : C(ℝ≥0, ℝ) :=
    ⟨fun t => 2 * n * max 0 ((t : ℝ) - R), by fun_prop⟩
  have hshift (n : ℕ) : shift n T = 2 * n := by simp [shift, T]
  let A (n : ℕ) := (fun w : C(ℝ≥0, ℝ) => shift n + w) ⁻¹' S
  have hfinA : μ (⋃ n, A n) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (iUnion_subset fun n w hw => hBU ?_)) hμU
    intro t ht
    have hh := hw.1 ht
    change 2 * n * max 0 ((t : ℝ) - R) + w t ∈ Metric.ball 0 ε at hh
    simpa [max_eq_left (sub_nonpos.mpr (show (t : ℝ) ≤ R from hR ht))] using hh
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    have ⟨hi₁, hi₂⟩ := hi.2
    have ⟨hj₁, hj₂⟩ := hj.2
    simp only [ContinuousMap.add_apply, hshift] at hi₁ hi₂ hj₁ hj₂
    rcases lt_or_gt_of_ne hij with h | h
    · have := (show (i : ℝ) + 1 ≤ j by exact_mod_cast h)
      linarith
    · have := (show (j : ℝ) + 1 ≤ i by exact_mod_cast h)
      linarith
  rw [measure_iUnion hd (fun n => hS.measurableSet.preimage (measurable_const.add measurable_id)),
    show (fun n => μ (A n)) = fun _ : ℕ => μ S from
      funext fun n => measure_preimage_add μ (shift n) S,
    ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'] at hfinA
  exact lt_irrefl _ hfinA

/-- Every locally finite translation-invariant Borel measure on this path space
vanishes. A countable subcover by translates of each nonempty open set gives
the open-positivity needed for the obstruction above. -/
theorem locally_finite_translation_invariant_path_measure_eq_zero
    (μ : Measure C(ℝ≥0, ℝ)) [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ] : μ = 0 := by
  by_contra h
  have hopen : μ.IsOpenPosMeasure := by
    constructor
    rintro U hU ⟨u, hu⟩ hμ
    let A (x : C(ℝ≥0, ℝ)) := (fun w => x + w) ⁻¹' U
    have hcover : univ ⊆ ⋃ x, A x := by
      intro w _
      exact mem_iUnion.mpr ⟨u - w, by simpa [A] using hu⟩
    obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover A
      (fun _ => hU.preimage (continuous_const.add continuous_id)) hcover
    exact h (Measure.measure_univ_eq_zero.mp (measure_mono_null hf
      (measure_iUnion_null fun n => (measure_preimage_add μ (f n) U).trans hμ)))
  exact no_locally_finite_translation_invariant_open_positive_path_measure μ inferInstance

end ProSto.Brownian
