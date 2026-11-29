import ProSto.Martingales.ContinuousLocalGridTransform
import ProSto.Martingales.ContinuousLocalGridEnergy

/-! Primitive L2 martingale orthogonality and finite quadratic expectations,
without a uniform path bound, fourth moments, Gaussian laws or a supplied
isometry/energy contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_l2_increment_cross_zero (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, M s ω*(M t ω-M s ω) ∂P)=0 := by
  let D : Ω → ℝ := fun ω => M t ω-M s ω
  have hi : Integrable (fun ω => M s ω*D ω) P := (h2 s).integrable_mul ((h2 t).sub (h2 s))
  have hd : Integrable D P := (hM.integrable t).sub (hM.integrable s)
  have hp := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hi hd
  have hd0 : P[D | F s] =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hs := condExp_sub (hM.integrable t) (hM.integrable s) (F s)
    have hc := condExp_of_stronglyMeasurable (F.le s) (hM.stronglyMeasurable s) (hM.integrable s)
    filter_upwards [hs,hM.condExp_ae_eq hst] with ω hsω hmω
    change P[M t-M s | F s] ω=0
    rw [hsω]
    change P[M t | F s] ω-P[M s | F s] ω=0
    rw [hmω,congrFun hc ω]
    ring
  calc
    _ = ∫ ω, P[(fun ω => M s ω*D ω) | F s] ω ∂P := (integral_condExp (F.le s)).symm
    _ = ∫ ω, M s ω*P[D | F s] ω ∂P := integral_congr_ae hp
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hd0] with ω hω
      change M s ω*P[D | F s] ω=0
      rw [hω]
      simp

 theorem continuousLocal_l2_increment_second_moment (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (M t ω-M s ω)^2 ∂P)=(∫ ω, (M t ω)^2 ∂P)-(∫ ω, (M s ω)^2 ∂P) := by
  have hi : Integrable (fun ω => M s ω*(M t ω-M s ω)) P :=
    (h2 s).integrable_mul ((h2 t).sub (h2 s))
  have hisq : Integrable (fun ω => (M t ω)^2-(M s ω)^2) P :=
    (h2 t).integrable_sq.sub (h2 s).integrable_sq
  have he : (fun ω => (M t ω-M s ω)^2)=
      (fun ω => (M t ω)^2-(M s ω)^2-2*(M s ω*(M t ω-M s ω))) := by
    funext ω
    ring
  rw [he,integral_sub hisq (hi.const_mul 2),
    integral_sub (h2 t).integrable_sq (h2 s).integrable_sq,integral_const_mul,
    continuousLocal_l2_increment_cross_zero hM h2 hst]
  ring

 theorem continuousLocal_l2_gridQuadratic_integrable (h2 : ∀ t, MemLp (M t) 2 P)
    (a : ℕ → ℝ≥0) (N : ℕ) : Integrable (continuousLocal_gridQuadraticSum M a N) P :=
  integrable_finsetSum _ (fun i _ => ((h2 (a (i+1))).sub (h2 (a i))).integrable_sq)

 theorem continuousLocal_l2_gridQuadratic_expectation (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    (∫ ω, continuousLocal_gridQuadraticSum M a N ω ∂P)=
      (∫ ω, (M (a N) ω)^2 ∂P)-(∫ ω, (M (a 0) ω)^2 ∂P) := by
  unfold continuousLocal_gridQuadraticSum
  have hi (i : ℕ) : Integrable (fun ω => (M (a (i+1)) ω-M (a i) ω)^2) P :=
    ((h2 (a (i+1))).sub (h2 (a i))).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [continuousLocal_l2_increment_second_moment hM h2 (ha (Nat.le_succ _))]
  exact Finset.sum_range_sub (fun i => ∫ ω, (M (a i) ω)^2 ∂P) N

end
end ProSto.Martingales
