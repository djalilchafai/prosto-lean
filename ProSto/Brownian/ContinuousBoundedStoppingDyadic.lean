import Mathlib
import ProSto.Poisson.PoissonStoppingDyadicApproximation

/-! Continuous-time bounded optional stopping via the source's upper-dyadic
approximation. This is a generic martingale extension needed by `bmhit`,
not an assumed Brownian stopped-exponential contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

lemma boundedStopping_dyadic_ne_top {Ω : Type*} (T : Ω → ℝ≥0∞)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) (ω : Ω) : T ω ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (hb ω)

lemma boundedStopping_dyadic_bound {Ω : Type*} (T : Ω → ℝ≥0∞)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) (n : ℕ) (ω : Ω) :
    poissonStoppingDyadic T n ω ≤ ((R + 1 : ℝ≥0) : ℝ≥0∞) := by
  have hn := boundedStopping_dyadic_ne_top T R hb ω
  have ht : (T ω).toNNReal ≤ R :=
    ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn).trans_le (hb ω))
  rw [poissonStoppingDyadic, ite_eq_right hn, ENNReal.coe_le_coe]
  exact (poissonDyadicUpper_le n _).trans (add_le_add ht
    (pow_le_one₀ (by positivity : (0 : ℝ≥0) ≤ 1/2) (by norm_num)))

lemma boundedStopping_dyadic_countable_range {Ω : Type*} (T : Ω → ℝ≥0∞)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) (n : ℕ) :
    (Set.range (poissonStoppingDyadic T n)).Countable := by
  apply (Set.countable_range (fun k : ℕ =>
    (poissonDyadicTime n (k+1) : ℝ≥0∞))).mono
  rintro y ⟨ω, rfl⟩
  refine ⟨Nat.floor ((T ω).toNNReal * (2 : ℝ≥0)^n), ?_⟩
  simp [poissonStoppingDyadic, boundedStopping_dyadic_ne_top T R hb ω,
    poissonDyadicUpper, poissonDyadicTime]

/-- Each upper-dyadic sample is the conditional expectation of the same
integrable terminal variable at time R+1. -/
theorem continuousBoundedStopping_dyadic_condExp {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) (n : ℕ) :
    (fun ω => M (poissonDyadicUpper n (T ω).toNNReal) ω) =ᵐ[P]
      P[M (R+1) | (poissonStoppingDyadic_isStoppingTime F T hT n).measurableSpace] := by
  have hh := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (poissonStoppingDyadic_isStoppingTime F T hT n)
    (boundedStopping_dyadic_bound T R hb n)
    (boundedStopping_dyadic_countable_range T R hb n)
  filter_upwards [hh] with ω hω
  have he (x : ℝ≥0) : (x : ℝ≥0∞).untopA = x := by
    rw [WithTop.untopA_eq_untop ENNReal.coe_ne_top]
    rfl
  simpa [stoppedValue, poissonStoppingDyadic,
    boundedStopping_dyadic_ne_top T R hb ω, he] using hω

/-- Uniform integrability comes from conditional expectations, so continuity
may be used to pass to the genuine bounded stopping time. -/
theorem continuousBoundedStopping_dyadic_uniformIntegrable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) :
    UniformIntegrable (fun n ω => M (poissonDyadicUpper n (T ω).toNNReal) ω) 1 P := by
  have hh := (hM.integrable (R+1)).uniformIntegrable_condExp
    (fun n => (poissonStoppingDyadic_isStoppingTime F T hT n).measurableSpace_le)
  exact hh.ae_eq (fun n => (continuousBoundedStopping_dyadic_condExp P F M hM T hT R hb n).symm)
/-- Continuous-time bounded optional stopping, proved by countable-range
sampling, common-terminal conditional-expectation UI, and the actual path limit. -/
theorem continuousBoundedStopping_integral {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) :
    Integrable (fun ω => M (T ω).toNNReal ω) P ∧
      (∫ ω, M (T ω).toNNReal ω ∂P) = ∫ ω, M 0 ω ∂P := by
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
      eLpNorm_one_eq_lintegral_enorm ((hUI.aestronglyMeasurable n).sub hz.aestronglyMeasurable)
    simpa only [he] using hLp
  have hintlim := tendsto_integral_of_L1 z hz.aestronglyMeasurable
    (Eventually.of_forall (fun n => (hUI.memLp n).integrable le_rfl)) hL1
  have hcap : (∫ ω, M (R+1) ω ∂P) = ∫ ω, M 0 ω ∂P := by
    symm
    simpa using hM.setIntegral_eq (i := 0) (j := R+1) zero_le MeasurableSet.univ
  have hge (n : ℕ) : (∫ ω, g n ω ∂P) = ∫ ω, M 0 ω ∂P := by
    rw [integral_congr_ae (continuousBoundedStopping_dyadic_condExp P F M hM T hT R hb n),
      integral_condExp (poissonStoppingDyadic_isStoppingTime F T hT n).measurableSpace_le]
    exact hcap
  refine ⟨hz.integrable le_rfl, ?_⟩
  exact tendsto_nhds_unique hintlim (by simpa only [hge] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ ω, M 0 ω ∂P) atTop (𝓝 _)))

end ProSto.Brownian
