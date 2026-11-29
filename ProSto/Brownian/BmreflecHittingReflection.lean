import ProSto.Brownian.BrownianFiniteStoppedPathSymmetry

/-! Source bmreflec(i): apply the derived joint sign symmetry of (T_a,B*)
to evaluation at t-T_a; the latter is justified by countable dyadic limits. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma scalarBrownianStoppedShift_reconstruct {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0)
    (ht : T ω ≤ (t : ℝ≥0∞)) :
    scalarBrownianStoppedShift B T ω (t - (T ω).toNNReal) =
      B t ω - B (T ω).toNNReal ω := by
  have hf : T ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have ht' : (T ω).toNNReal ≤ t :=
    ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hf).trans_le ht)
  simp [scalarBrownianStoppedShift, sourceBrownianStoppedShift,
    sourceBrownianStoppedValue, sourceBrownianStoppedFuture, hf,
    add_tsub_cancel_of_le ht', Pi.sub_apply]

/-- The hitting-event reflection identity, derived for actual raw hits.
No stopped-path or reflection contract is an input. -/
theorem bmreflec_hitting_reflection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a b : ℝ) (t : ℝ≥0) :
    P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω ≤ b} =
      P {ω | brownianLevelHittingTime B a ω ≤ t ∧ 2*a-b ≤ B t ω} := by
  let F := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)
  let T := brownianLevelHittingTime B a
  let Y := scalarBrownianStoppedShift B T
  have hBadapt : ∀ r, Measurable[F r] (B r) := fun r =>
    (bmprop_natural_adapted B hm r).mono (brownianNullAugmentedFiltration_base_le P _ r) le_rfl
  have hT : IsStoppingTime F T := brownianLevelHittingTime_isStoppingTime P F
    (brownianNullAugmentedFiltration_complete P _) B hBadapt hB.cont a
  have hf : ∀ᵐ ω ∂P, T ω < ∞ :=
    (brownianLevelHittingTime_finite_ae hB hm).mono fun ω hω => (hω a).1
  have hs := scalarBrownian_finite_stopped_pair_symmetry P B hB hm T hT hf
  let u : ℝ≥0∞ → ℝ≥0 := fun r => t-r.toNNReal
  have hu : Measurable u := measurable_const.sub ENNReal.measurable_toNNReal
  let X : Ω → ℝ≥0∞ × ℝ := fun ω => (T ω, Y ω (u (T ω)))
  let Z : Ω → ℝ≥0∞ × ℝ := fun ω => (T ω, -Y ω (u (T ω)))
  have hX : AEMeasurable X P := brownian_random_path_evaluation_aemeasurable
    P T hT.measurable' Y hs.1 hs.2.1 u hu
  have hneg : AEMeasurable (fun ω r => -Y ω r) P :=
    (Measurable.of_eval (fun r => (measurable_pi_apply r).neg)).comp_aemeasurable hs.1
  have hZ : AEMeasurable Z P := brownian_random_path_evaluation_aemeasurable
    P T hT.measurable' _ hneg (hs.2.1.mono fun ω hω => hω.neg) u hu
  have hmap : P.map X = P.map Z := brownian_random_path_evaluation_symmetry
    P T hT.measurable' Y hs.1 hs.2.1 u hu hs.2.2
  let K : Set (ℝ≥0∞ × ℝ) := {p | p.1 ≤ t ∧ p.2 ≤ b-a}
  have hK : MeasurableSet K :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  have he : P (X ⁻¹' K) = P (Z ⁻¹' K) := by
    calc
      P (X ⁻¹' K) = (P.map X) K := (Measure.map_apply_of_aemeasurable hX hK).symm
      _ = (P.map Z) K := by rw [hmap]
      _ = P (Z ⁻¹' K) := Measure.map_apply_of_aemeasurable hZ hK
  have hL : {ω | T ω ≤ t ∧ B t ω ≤ b} =ᵐ[P] X ⁻¹' K := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
    have hh := (hω a).2
    by_cases ht : T ω ≤ (t : ℝ≥0∞)
    · have hv : Y ω (u (T ω)) = B t ω-a :=
        (scalarBrownianStoppedShift_reconstruct B T ω t ht).trans (by rw [hh])
      change (T ω ≤ t ∧ B t ω ≤ b) = (T ω ≤ t ∧ Y ω (u (T ω)) ≤ b-a)
      rw [hv]
      apply propext
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    · simp [X, K, ht]
  have hR : {ω | T ω ≤ t ∧ 2*a-b ≤ B t ω} =ᵐ[P] Z ⁻¹' K := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
    have hh := (hω a).2
    by_cases ht : T ω ≤ (t : ℝ≥0∞)
    · have hv : Y ω (u (T ω)) = B t ω-a :=
        (scalarBrownianStoppedShift_reconstruct B T ω t ht).trans (by rw [hh])
      change (T ω ≤ t ∧ 2*a-b ≤ B t ω) = (T ω ≤ t ∧ -Y ω (u (T ω)) ≤ b-a)
      rw [hv]
      apply propext
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    · simp [Z, K, ht]
  exact (measure_congr hL).trans (he.trans (measure_congr hR).symm)
end ProSto.Brownian
