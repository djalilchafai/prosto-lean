import ProSto.Brownian.ContinuousBoundedStoppingDyadic
import ProSto.Brownian.SourceBrownianStoppedValueAEMeasurable

/-! Bounded continuous optional stopping on actual stopping-field events.
Countable upper dyadics supply conditional expectations and L1 convergence;
the finite-event bridge retains the literal ambient stopping sigma algebra.
This prepares the stopped Brownian martingale needed for excursion L2 bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_bounded_optional_setIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R)
    (A : Set Ω) (hA : MeasurableSet[@sourcePoissonStoppingSigma Ω mΩ F T hT] A) :
    (∫ ω in A, M (T ω).toNNReal ω ∂P) = ∫ ω in A, M (R+1) ω ∂P := by
  let g : ℕ → Ω → ℝ := fun n ω => M (poissonDyadicUpper n (T ω).toNNReal) ω
  let z : Ω → ℝ := fun ω => M (T ω).toNNReal ω
  have hUI : UniformIntegrable g 1 P :=
    continuousBoundedStopping_dyadic_uniformIntegrable P F M hM T hT R hb
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (z ω)) := by
    filter_upwards [hc] with ω hω
    exact hω.continuousAt.tendsto.comp (poissonDyadicUpper_tendsto _)
  have hz : MemLp z 1 P := hUI.memLp_of_ae_tendsto hlim
  have hLp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    hUI.aestronglyMeasurable hz hUI.unifIntegrable hlim
  have hL1 : Tendsto (fun n => ∫⁻ ω, ‖g n ω - z ω‖ₑ ∂P) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (g n - z) 1 P = ∫⁻ ω, ‖g n ω - z ω‖ₑ ∂P :=
      eLpNorm_one_eq_lintegral_eNorm ((hUI.aestronglyMeasurable n).sub hz.aestronglyMeasurable)
    simpa only [he] using hLp
  have hAM := sourcePoisson_stoppingSigma_finite_transfer F T hT A hA
  have hfinite : {ω | T ω < ∞} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (hb ω).trans_lt ENNReal.coe_lt_top
  rw [hfinite, inter_univ] at hAM
  have hval (n : ℕ) : (∫ ω in A, g n ω ∂P) = ∫ ω in A, M (R+1) ω ∂P := by
    let hn := poissonStoppingDyadic_isStoppingTime F T hT n
    have hAn : MeasurableSet[hn.measurableSpace] A :=
      hT.measurableSpace_mono hn (poissonStoppingDyadic_le T n) _ hAM
    rw [integral_congr_ae (ae_restrict_of_ae
      (continuousBoundedStopping_dyadic_condExp P F M hM T hT R hb n)),
      setIntegral_condExp hn.measurableSpace_le (hM.integrable (R+1)) hAn]
  have hconv := tendsto_setIntegral_of_L1 z hz.aestronglyMeasurable
    (Eventually.of_forall fun n => (hUI.memLp n).integrable le_rfl) hL1 A
  exact tendsto_nhds_unique hconv (by simpa only [hval] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ ω in A, M (R+1) ω ∂P) atTop (𝓝 _)))

end ProSto.Basics
