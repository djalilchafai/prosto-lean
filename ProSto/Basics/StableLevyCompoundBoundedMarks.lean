import ProSto.Basics.StableLevyCompoundClockMoments
import ProSto.Basics.StableLevyCompoundPathScalarLaws

/-! Actual bounded-mark path estimates and L2 integrability, used only
for the derived bounded small-jump bands. No boundedness or extra moment
is imposed on the original heavy-tailed variables or large-jump marks. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_mark_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (j : ℕ) :
    HasLaw (fun ω : StableLevyCompoundPathSample => ω.2 j) μ (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  exact (stableLevyOriginalCoordinate_hasLaw μ j).fun_comp
    (measurePreserving_snd : MeasurePreserving Prod.snd (stableLevyCompoundPathInput μ rate) (stableLevyOriginalIidLaw μ)).hasLaw

theorem stableLevyCompoundPath_bounded_marks_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) :
    ∀ᵐ ω ∂stableLevyCompoundPathInput μ rate, ∀ j, |ω.2 j| ≤ (b : ℝ) := by
  apply ae_all_iff.mpr
  intro j
  exact ((stableLevyCompoundPath_mark_hasLaw μ rate hr j).ae_iff
    (p := fun x : ℝ => |x| ≤ (b : ℝ)) (by fun_prop)).mpr hb

theorem stableLevy_bounded_mark_memLp_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) : MemLp (id : ℝ → ℝ) 2 μ := by
  apply MemLp.of_bound measurable_id.aestronglyMeasurable (b : ℝ)
  simpa only [id_eq,Real.norm_eq_abs] using hb

theorem stableLevyCompoundPath_partial_sum_bound_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) :
    ∀ᵐ ω ∂stableLevyCompoundPathInput μ rate, ∀ n : ℕ,
      ‖∑ j ∈ Finset.range n, ω.2 j‖ ≤ (b : ℝ)*(n : ℝ) := by
  filter_upwards [stableLevyCompoundPath_bounded_marks_ae μ rate hr b hb] with ω hω
  intro n
  calc
    ‖∑ j ∈ Finset.range n, ω.2 j‖ ≤ ∑ j ∈ Finset.range n, ‖ω.2 j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, (b : ℝ) :=
      Finset.sum_le_sum (fun j _ => by simpa only [Real.norm_eq_abs] using hω j)
    _ = (b : ℝ)*(n : ℝ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem stableLevyCompoundPath_norm_bound_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) :
    ∀ᵐ ω ∂stableLevyCompoundPathInput μ rate, ∀ t : ℝ≥0,
      ‖stableLevyCompoundPath ω t‖ ≤ (b : ℝ)*(sourcePoissonCount ω.1.val t : ℝ) := by
  filter_upwards [stableLevyCompoundPath_bounded_marks_ae μ rate hr b hb] with ω hω
  intro t
  calc
    ‖stableLevyCompoundPath ω t‖ ≤ ∑ j ∈ Finset.range (sourcePoissonCount ω.1.val t), ‖ω.2 j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (sourcePoissonCount ω.1.val t), (b : ℝ) :=
      Finset.sum_le_sum (fun j _ => by simpa only [Real.norm_eq_abs] using hω j)
    _ = (b : ℝ)*(sourcePoissonCount ω.1.val t : ℝ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem stableLevyCompoundPath_memLp_two_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    MemLp (fun ω => stableLevyCompoundPath ω t) 2 (stableLevyCompoundPathInput μ rate) := by
  apply ((stableLevyCompoundPath_count_memLp_two μ rate hr t).const_mul (b : ℝ)).mono'
    (stableLevyCompoundPath_measurable t).aestronglyMeasurable
  exact (stableLevyCompoundPath_norm_bound_ae μ rate hr b hb).mono (fun ω hω => hω t)

theorem stableLevyCompoundPoissonLaw_memLp_two_bounded_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (r : ℝ≥0) : MemLp id 2 (stableLevyCompoundPoissonLaw μ r) := by
  have hh : HasLaw (fun ω : StableLevyCompoundPathSample => stableLevyCompoundPath ω r)
      (stableLevyCompoundPoissonLaw μ (Real.toNNReal ((1 : ℝ)*((r : ℝ)-(0 : ℝ))))) (stableLevyCompoundPathInput μ 1) := by
    apply (stableLevyCompoundPath_sub_hasLaw μ 1 (by norm_num) 0 r (by positivity)).congr
    apply Eventually.of_forall
    intro ω
    dsimp only
    rw [stableLevyCompoundPath_zero,sub_zero]
  have hr : Real.toNNReal ((1 : ℝ)*((r : ℝ)-(0 : ℝ))) = r := by simp
  rw [hr] at hh
  have hid : HasLaw (id : ℝ → ℝ) (stableLevyCompoundPoissonLaw μ r) (stableLevyCompoundPoissonLaw μ r) :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  exact (hh.identDistrib hid).memLp_iff.mp (stableLevyCompoundPath_memLp_two_bounded_marks μ 1 (by norm_num) b hb r)

end ProSto.Basics
