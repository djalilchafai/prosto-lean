import ProSto.Brownian.FrenchExpectationMonotoneClass
import ProSto.Brownian.SourceShiftedVectorGermIndependence

/-! Brownian increments strictly after a fixed time are independent of the
whole right germ at that time. Approximate the fixed origin from above in
bounded continuous finite-dimensional tests. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace ProSto.Brownian

theorem brownian_right_germ_indep_future {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r)) (t : ℝ≥0) :
    let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
    Indep (F.rightCont t) (MeasurableSpace.comap (fun ω r => B (t+r) ω - B t ω) inferInstance) P := by
  let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
  let W := fun (u : ℝ≥0) ω (r : ℝ≥0) => B (u+r) ω - B u ω
  have hWm (u : ℝ≥0) : Measurable (W u) := Measurable.of_eval fun r => (hm _).sub (hm u)
  let ε := fun n : ℕ => (1 / ((n:ℝ≥0)+1) : ℝ≥0)
  have he : Tendsto ε atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  let u := fun n => t+ε n
  have hu : Tendsto u atTop (𝓝 t) := by simpa [u] using he.const_add t
  have htu (n : ℕ) : t < u n := lt_add_of_pos_right t (by dsimp [ε]; positivity)
  change Indep (F.rightCont t) (MeasurableSpace.comap (W t) inferInstance) P
  apply indep_comap_process_of_bcf (F.rightCont.le t) (fun r => ((hm _).sub (hm _)).aemeasurable)
  intro A hA S f
  let H := fun (u : ℝ≥0) ω => f (fun j : S => W u ω j)
  have hH (u : ℝ≥0) : Measurable (H u) := f.continuous.measurable.comp
    (Measurable.of_eval fun j => (hm _).sub (hm u))
  have hi (n : ℕ) : (∫ ω in A, H (u n) ω ∂P) = P.real A * ∫ ω, H (u n) ω ∂P := by
    have hsub : F.rightCont t ≤ F (u n) := by rw [Filtration.rightCont_eq]; exact iInf₂_le _ (htu n)
    have hchi : Measurable[F (u n)] (A.indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator (hsub A hA)
    have hshift : Indep (MeasurableSpace.comap (W (u n)) inferInstance) (F (u n)) P := by
      change Indep _ (Filtration.natural B (fun r => (hm r).stronglyMeasurable) (u n)) P
      rw [Filtration.natural_eq_comap]
      exact hB.toIsPreBrownianReal.indepFun_shift (u n)
    have hI : IndepFun (W (u n)) (A.indicator (fun _ => (1:ℝ))) P :=
      indep_of_indep_of_le_right hshift hchi.comap_le
    let g := fun (w : ℝ≥0 → ℝ) => f (fun j : S => w j)
    have hg : Measurable g := f.continuous.measurable.comp (Measurable.of_eval fun j => measurable_pi_apply _)
    exact (frenchExpectation_of_indep (F.rightCont.le t A hA) (hH _)
      ⟨‖f‖,fun _ => f.norm_coe_le_norm _⟩ (hI.comp hg measurable_id)).2.2
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => H (u n) ω) atTop (𝓝 (H t ω)) := by
    filter_upwards [hB.cont] with ω hc
    apply f.continuous.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((hc.tendsto _).comp (hu.add_const j.1)).sub ((hc.tendsto _).comp hu)
  have hlim (Q : Measure Ω) [IsFiniteMeasure Q] (hQ : Q ≪ P) :
      Tendsto (fun n => ∫ ω, H (u n) ω ∂Q) atTop (𝓝 (∫ ω, H t ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hH _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun _ => f.norm_coe_le_norm _) (hQ.ae_le hl)
  have hfull := (hlim P Measure.AbsolutelyContinuous.rfl).const_mul (P.real A)
  have hpart := hlim (P.restrict A) (Measure.absolutelyContinuous_restrict)
  exact tendsto_nhds_unique hpart (hfull.congr (fun n => (hi n).symm))

end ProSto.Brownian
