import ProSto.Martingales.ContinuousLocalAdaptedLeftMartingaleLimit
import ProSto.Martingales.ContinuousLocalSimpleQuadraticVariation

/-! The actual quadratic candidate from the constructed adapted left-sum
limit and its physical dyadic quadratic approximation. Monotonicity is not
assumed or asserted in this construction lemma. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_boundedQuadraticCandidate {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (M t ω)^2-(M 0 ω)^2-2*continuousLocal_dyadicLeftLiminf M u t ω

lemma continuousLocal_boundedQuadraticCandidate_zero {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℕ) (ω : Ω) :
    continuousLocal_boundedQuadraticCandidate M u 0 ω=0 := by
  simp [continuousLocal_boundedQuadraticCandidate,continuousLocal_dyadicLeftLiminf_zero]

lemma continuousLocal_boundedQuadraticCandidate_stronglyAdapted {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M) (u : ℕ → ℕ) :
    StronglyAdapted F (continuousLocal_boundedQuadraticCandidate M u) := by
  intro t
  have hs := ((hm t).mul (hm t)).sub
    (((hm 0).mono (F.mono bot_le)).mul ((hm 0).mono (F.mono bot_le)))
  convert hs.sub ((continuousLocal_dyadicLeftLiminf_stronglyAdapted F M hm u t).const_mul 2) using 1
  funext ω
  simp [continuousLocal_boundedQuadraticCandidate,pow_two]


lemma continuousLocal_physicalQuadratic_candidate_limit {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℕ) (T : ℕ) (t : ℝ≥0) (ht : t ≤ (T : ℝ≥0))
    (ω : Ω) (hl : Tendsto (fun k => continuousLocal_globalDyadicLeft M (u k) t ω)
      atTop (𝓝 (continuousLocal_dyadicLeftLiminf M u t ω))) :
    Tendsto (fun k => continuousLocal_simpleQuadraticSum M
      (continuousLocal_physicalDyadicTime (u k)) (T*(2 : ℕ)^(u k)) t ω) atTop
      (𝓝 (continuousLocal_boundedQuadraticCandidate M u t ω)) := by
  have he (n : ℕ) : continuousLocal_simpleQuadraticSum M
      (continuousLocal_physicalDyadicTime n) (T*(2 : ℕ)^n) t ω=
      (M t ω)^2-(M 0 ω)^2-2*continuousLocal_globalDyadicLeft M n t ω := by
    have hh := continuousLocal_simpleLeftSum_quadratic_identity M
      (continuousLocal_physicalDyadicTime n) (continuousLocal_physicalDyadicTime_mono n)
      (T*(2 : ℕ)^n) t ω
    rw [continuousLocal_physicalDyadicTime_integer_horizon,
      continuousLocal_physicalDyadicTime_zero,min_eq_left ht,min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)] at hh
    have hi := congrFun (continuousLocal_globalDyadicLeft_on_horizon M n T t ht) ω
    change continuousLocal_globalDyadicLeft M n t ω=
      continuousLocal_simpleLeftSum M (continuousLocal_physicalDyadicTime n) (T*(2 : ℕ)^n) t ω at hi
    change (M t ω)^2-(M 0 ω)^2=2*continuousLocal_simpleLeftSum M
      (continuousLocal_physicalDyadicTime n) (T*(2 : ℕ)^n) t ω+
      continuousLocal_simpleQuadraticSum M (continuousLocal_physicalDyadicTime n) (T*(2 : ℕ)^n) t ω at hh
    rw [← hi] at hh
    linarith
  simpa only [he,continuousLocal_boundedQuadraticCandidate] using
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hl))

end
end ProSto.Martingales
