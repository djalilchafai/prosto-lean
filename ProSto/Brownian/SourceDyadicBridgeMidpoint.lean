import ProSto.Gaussian.ConditionalRegressionKernel
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! The independent normal innovation in the recursive midpoint construction of
a Brownian bridge, referred to in the footnote at Brownian lines 1361–1362. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section
namespace ProSto.Brownian

/-- The deviation from linear interpolation at the midpoint of [a,a+2h]. -/
def bridgeMidpointInnovation {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (ω : Ω) : ℝ :=
  B (a+h) ω - (1/2 : ℝ) * (B a ω + B (a+h+h) ω)

/-- The midpoint equals the endpoint average plus a centered normal of variance h/2.
The innovation is independent even of the whole path outside the interval interior,
which in particular includes both endpoints and any already sampled coarser grid. -/
theorem brownian_bridge_midpoint_innovation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (a h : ℝ≥0) :
    let R := bridgeMidpointInnovation B a h
    (∀ ω, B (a+h) ω = (B a ω + B (a+h+h) ω)/2 + R ω) ∧
    HasLaw R (gaussianReal 0 (h/2)) P ∧
    IndepFun R (fun ω (u : {u : ℝ≥0 // u ≤ a ∨ a+h+h ≤ u}) => B u.1 ω) P := by
  let R := bridgeMidpointInnovation B a h
  let T := {u : ℝ≥0 // u ≤ a ∨ a+h+h ≤ u}
  let X (_ : Unit) := R
  let Y (u : T) := B u.1
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (_ | u)
    · refine ⟨{a, a+h, a+h+h},
        { toFun z := z ⟨a+h,by simp⟩ - (1/2 : ℝ) *
            (z ⟨a,by simp⟩ + z ⟨a+h+h,by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp [smul_eq_mul]; ring }, fun _ => rfl⟩
    · refine ⟨{u.1},
        { toFun z := z ⟨u.1,by simp⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }, fun _ => rfl⟩
  have hGR : HasGaussianLaw R P := hXY.hasGaussianLaw_eval (.inl ())
  have hb (u : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have cov (t : ℝ≥0) : covariance R (B t) P =
      (min (a+h) t : ℝ≥0) - (1/2 : ℝ)*((min a t : ℝ≥0) + (min (a+h+h) t : ℝ≥0)) := by
    change covariance (B (a+h) - (fun ω => (1/2 : ℝ)*((B a + B (a+h+h)) ω))) (B t) P = _
    rw [covariance_sub_left (hb _) (((hb _).add (hb _)).const_mul _) (hb _),
      covariance_const_mul_left, covariance_add_left (hb _) (hb _) (hb _)]
    simp only [hB.covariance_eval, NNReal.coe_add, NNReal.coe_min]
  have h₀ : a ≤ a+h := by simp
  have h₁ : a+h ≤ a+h+h := by simp
  have hout {u : ℝ≥0} (hu : u ≤ a ∨ a+h+h ≤ u) : covariance R (B u) P = 0 := by
    rw [cov]
    rcases hu with hu | hu
    · rw [min_eq_right (hu.trans h₀), min_eq_right hu, min_eq_right (hu.trans (h₀.trans h₁))]
      ring
    · rw [min_eq_left (h₁.trans hu), min_eq_left (h₀.trans (h₁.trans hu)), min_eq_left hu]
      push_cast
      ring
  have hi := hXY.indepFun_of_covariance_eq_zero (fun _ => hGR.aemeasurable)
    (fun u => hB.aemeasurable u.1) (fun _ u => hout u.2)
  have hmean : P[R] = 0 := by
    change (∫ ω, B (a+h) ω - (1/2 : ℝ)*(B a ω + B (a+h+h) ω) ∂P) = 0
    have hs : Integrable (fun ω => (1/2 : ℝ)*(B a ω + B (a+h+h) ω)) P :=
      ((hB.integrable_eval a).add (hB.integrable_eval (a+h+h))).const_mul _
    rw [integral_sub (hB.integrable_eval (a+h)) hs,
      integral_const_mul, integral_add (hB.integrable_eval _) (hB.integrable_eval _)]
    simp only [hB.integral_eval]
    ring
  have hmid : covariance R (B (a+h)) P = (h : ℝ)/2 := by
    rw [cov, min_self, min_eq_left h₀, min_eq_right h₁]
    push_cast
    ring
  have hvar : Var[R; P] = (h : ℝ)/2 := by
    rw [← covariance_self hGR.aemeasurable]
    change covariance R (B (a+h) - (fun ω => (1/2 : ℝ)*((B a + B (a+h+h)) ω))) P = _
    rw [covariance_sub_right hGR.memLp_two (hb _) (((hb _).add (hb _)).const_mul _),
      covariance_const_mul_right, covariance_add_right hGR.memLp_two (hb _) (hb _),
      hmid, hout (.inl le_rfl), hout (.inr le_rfl)]
    ring
  refine ⟨fun ω => by dsimp [bridgeMidpointInnovation]; ring, ⟨hGR.aemeasurable, ?_⟩, ?_⟩
  · rw [hGR.map_eq_gaussianReal, hmean, hvar]
    congr 1
    ext
    simp
    positivity
  · exact hi.comp (measurable_pi_apply ()) measurable_id

/-- The regular conditional law used to sample the next midpoint from its two
endpoints, on the original probability space. The zero-length interval is included. -/
theorem brownian_bridge_midpoint_conditional_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a h : ℝ≥0) :
    let V := fun ω => (B a ω, B (a+h+h) ω)
    ∀ᵐ z ∂P.map V, condDistrib (B (a+h)) V P z = gaussianReal ((z.1+z.2)/2) (h/2) := by
  let V := fun ω => (B a ω, B (a+h+h) ω)
  let R := bridgeMidpointInnovation B a h
  let pred (z : ℝ × ℝ) := (z.1+z.2)/2
  obtain ⟨he, hR, hi⟩ := brownian_bridge_midpoint_innovation hB a h
  let T := {u : ℝ≥0 // u ≤ a ∨ a+h+h ≤ u}
  let i : T := ⟨a,.inl le_rfl⟩
  let j : T := ⟨a+h+h,.inr le_rfl⟩
  have hind : IndepFun V R P :=
    (hi.comp measurable_id ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm
  have hRm : Measurable R := (hm _).sub (((hm _).add (hm _)).const_mul _)
  have hpred : Measurable pred := by dsimp [pred]; fun_prop
  have hc := ProSto.Gaussian.condDistrib_eq_shiftKernel_of_independent_residual
    V R (B (a+h)) ((hm _).prodMk (hm _)) hRm (hm _) pred hpred hind he
  filter_upwards [hc] with z hz
  rw [hz, ProSto.Gaussian.regressionShiftKernel_apply, hR.map_eq, gaussianReal_map_const_add]
  simp [pred]

end ProSto.Brownian
