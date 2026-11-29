import ProSto.Brownian.ContinuousBoundedStoppingDyadic
import ProSto.Brownian.BrownianScalarExponentialMartingale
import ProSto.Brownian.BrownianNullAugmentedFiltration
import ProSto.Brownian.BrownianFirstHitDomination
import ProSto.Brownian.BmhitLaplaceFromStoppedExponential

/-! Source `bmhit`, actual bounded-hit optional stopping followed by dominated
convergence. Actual hitting finiteness, hit value, stopping/measurability,
martingale identity and domination are derived, not imposed as contracts.
The density inversion is a subsequent source clause. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem bmhit_actual_stopped_exponential {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) (ha : 0 < a)
    (c : ℝ) (hc : 0 < c) :
    (∫ ω, Real.exp (c * B (brownianLevelHittingTime B a ω).toNNReal ω -
      c^2 * ((brownianLevelHittingTime B a ω).toNNReal : ℝ) / 2) ∂P) = 1 := by
  let F := scalarBrownianNaturalFiltration B hm
  let G := brownianNullAugmentedFiltration P F
  let T := brownianLevelHittingTime B a
  let M : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (c * B t ω - c^2 * (t : ℝ) / 2)
  have hGcomplete : BrownianCompleteFiltration P G :=
    brownianNullAugmentedFiltration_complete P F
  have hBadapt : ∀ t, Measurable[G t] (B t) := fun t =>
    (bmprop_natural_adapted B hm t).mono
      (brownianNullAugmentedFiltration_base_le P F t) le_rfl
  have hT : IsStoppingTime G T :=
    brownianLevelHittingTime_isStoppingTime P G hGcomplete B hBadapt hB.cont a
  have hM : Martingale M G P := brownianNullAugmentedFiltration_martingale P F M
    (scalarBrownian_exponential_martingale hB hm c)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hB.cont] with ω hω
    dsimp [M]
    fun_prop
  have hM0 : (∫ ω, M 0 ω ∂P) = 1 := by
    have he : M 0 =ᵐ[P] (fun _ => (1 : ℝ)) := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      simp [M, hω]
    rw [integral_congr_ae he]
    simp
  let Tn (n : ℕ) : Ω → ℝ≥0∞ := fun ω => min (T ω) ((n : ℝ≥0) : ℝ≥0∞)
  have hnstop (n : ℕ) : IsStoppingTime G (Tn n) := hT.min (isStoppingTime_const G (n : ℝ≥0))
  have hopt (n : ℕ) := continuousBoundedStopping_integral P G M hM hMc
    (Tn n) (hnstop n) (n : ℝ≥0) (fun ω => min_le_right _ _)
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖M ((Tn n ω).toNNReal) ω‖ ≤ Real.exp (c*a) := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hz
    exact brownian_stopped_exponential_bound B a ω hω (hz ▸ ha.le) c hc.le (n : ℝ≥0)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => M ((Tn n ω).toNNReal) ω) atTop
      (𝓝 (M (T ω).toNNReal ω)) := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
    have hf : T ω ≠ ∞ := (hω a).1.ne
    obtain ⟨N, hN⟩ := exists_nat_ge ((T ω).toNNReal : ℝ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hTn : T ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hf, ENNReal.coe_le_coe]
      exact_mod_cast hN.trans (show (N : ℝ) ≤ n from by exact_mod_cast hn)
    change M (T ω).toNNReal ω = M (min (T ω) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω
    rw [min_eq_left hTn]
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => Real.exp (c*a))
    (fun n => (hopt n).1.aestronglyMeasurable) (integrable_const _) hbound hlim
  have hval (n : ℕ) : (∫ ω, M ((Tn n ω).toNNReal) ω ∂P) = 1 :=
    (hopt n).2.trans hM0
  exact tendsto_nhds_unique hconv (by simpa only [hval] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))

/-- The displayed Laplace formula for the actual first-hit finite
representative. Its infinity branch is null, by the proved Brownian path theorem. -/
theorem bmhit_actual_laplace {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) (ha : 0 < a)
    (l : ℝ) (hl : 0 ≤ l) :
    (∫ ω, Real.exp (-l * ((brownianLevelHittingTime B a ω).toNNReal : ℝ)) ∂P) =
      Real.exp (-a * Real.sqrt (2*l)) := by
  let F := scalarBrownianNaturalFiltration B hm
  let G := brownianNullAugmentedFiltration P F
  have hBadapt : ∀ t, Measurable[G t] (B t) := fun t =>
    (bmprop_natural_adapted B hm t).mono
      (brownianNullAugmentedFiltration_base_le P F t) le_rfl
  have hTmeas := brownianLevelHittingTime_measurable P G
    (brownianNullAugmentedFiltration_complete P F) B hBadapt hB.cont a
  apply hittingTime_laplace_of_stopped_exponential
    (fun ω => (brownianLevelHittingTime B a ω).toNNReal)
    (ENNReal.measurable_toNNReal.comp hTmeas)
    (fun ω => B (brownianLevelHittingTime B a ω).toNNReal ω) a
  · filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
    exact (hω a).2
  · intro c hc
    have hh := bmhit_actual_stopped_exponential hB hm a ha c hc
    convert hh using 1
    congr 1
    ext ω
    congr 1
    ring
  · exact hl
/-- Source-facing form: the only completion assumption is the convention
explicitly printed next to `bmhit`; ambient completeness is a derived fact. -/
theorem bmhit_laplace_under_printed_convention {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) (ha : 0 < a)
    (l : ℝ) (hl : 0 ≤ l) :
    (∫ ω, Real.exp (-l * ((brownianLevelHittingTime B a ω).toNNReal : ℝ)) ∂P) =
      Real.exp (-a * Real.sqrt (2*l)) := by
  let : P.IsComplete := hcomplete.ambient_isComplete
  exact bmhit_actual_laplace hB hm a ha l hl

end ProSto.Brownian
