import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A finite-risk interpretation of ch-conditionnement.tex:663–664.
For convex functions on the whole real line we select the right derivative
as a supporting slope, including at nondifferentiable points. -/
open MeasureTheory Set Filter
noncomputable section
namespace ProSto.Conditioning.ConvexArchive

def rightSlope (φ : ℝ → ℝ) (y : ℝ) : ℝ := derivWithin φ (Ioi y) y

def bregmanLoss (φ : ℝ → ℝ) (x y : ℝ) : ℝ := φ x - φ y - rightSlope φ y * (x-y)

/-- Every finite convex function on the whole line admits this measurable
choice of supporting slopes, and its associated divergence is nonnegative. -/
theorem rightSlope_measurable_and_bregman_nonnegative (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Measurable (rightSlope φ) ∧ ∀ x y, 0 ≤ bregmanLoss φ x y := by
  have hm : Monotone (rightSlope φ) := by
    intro x y hxy
    exact hφ.monotoneOn_rightDeriv (by simp) (by simp) hxy
  refine ⟨hm.measurable,?_⟩
  intro x y
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := (hφ.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) hxy).trans
      (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hxy)).mp h
    unfold bregmanLoss rightSlope
    linarith
  · simp [bregmanLoss]
  · have h := hφ.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) hyx
    rw [slope_def_field] at h
    exact sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr hyx)).mp h)

/-- The finite-risk conditional Pythagorean identity and optimality of the
conditional mean for Bregman loss. All three integrability requirements
refer to displayed random variables and no orthogonality is a premise. -/
theorem conditional_bregman_pythagorean
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ m) (X : Ω → ℝ) (hX : Integrable X P)
    (Y : Ω → ℝ) (hY : Measurable[B] Y) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    let M := P[X|B]
    let D := bregmanLoss φ
    let W := fun ω => rightSlope φ (M ω) - rightSlope φ (Y ω)
    Integrable (fun ω => D (X ω) (M ω)) P →
    Integrable (fun ω => D (M ω) (Y ω)) P →
    Integrable (fun ω => W ω * (X ω-M ω)) P →
    (∫ ω, D (X ω) (Y ω) ∂P) =
      (∫ ω, D (X ω) (M ω) ∂P) + ∫ ω, D (M ω) (Y ω) ∂P ∧
    (∫ ω, D (X ω) (M ω) ∂P) ≤ ∫ ω, D (X ω) (Y ω) ∂P := by
  intro M D W h₁ h₂ h₃
  let _ : MeasurableSpace Ω := m
  have hM : StronglyMeasurable[B] M := stronglyMeasurable_condExp
  have hMi : Integrable M P := integrable_condExp
  have hg := rightSlope_measurable_and_bregman_nonnegative φ hφ
  have hW : StronglyMeasurable[B] W := ((hg.1.comp hM.measurable).sub (hg.1.comp hY)).stronglyMeasurable
  have hr : P[X-M|B] =ᵐ[P] (fun _ => 0) := by
    have hu := condExp_sub hX hMi B
    rw [condExp_of_stronglyMeasurable hB hM hMi] at hu
    exact hu.trans (Eventually.of_forall fun ω => sub_self (M ω))
  have hcancel : (∫ ω, W ω * (X ω-M ω) ∂P) = 0 := by
    have hz := condExp_mul_of_stronglyMeasurable_left hW h₃ (hX.sub hMi)
    calc
      _ = ∫ ω, P[W*(X-M)|B] ω ∂P := (integral_condExp hB).symm
      _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hz,hr] with ω he he'
        change P[W*(X-M)|B] ω = W ω * P[X-M|B] ω at he
        rw [he,he',mul_zero])
      _ = _ := integral_zero _ _
  have heq : (fun ω => D (X ω) (Y ω)) = fun ω => (D (X ω) (M ω) + D (M ω) (Y ω)) +
      W ω * (X ω-M ω) := by
    funext ω
    dsimp [D,bregmanLoss,W]
    ring
  have he : (∫ ω, D (X ω) (Y ω) ∂P) =
      (∫ ω, D (X ω) (M ω) ∂P) + ∫ ω, D (M ω) (Y ω) ∂P := by
    have hi : Integrable (fun ω => D (X ω) (M ω) + D (M ω) (Y ω)) P := h₁.add h₂
    rw [heq,integral_add hi h₃,integral_add h₁ h₂,hcancel,add_zero]
  exact ⟨he,he ▸ le_add_of_nonneg_right (integral_nonneg fun ω => hg.2 (M ω) (Y ω))⟩

/-- At the unconditional mean the expected Bregman loss equals the usual
finite Jensen dispersion. -/
theorem mean_bregmanLoss_eq_jensen_gap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P) (φ : ℝ → ℝ) (hφX : Integrable (fun ω => φ (X ω)) P) :
    let m := ∫ ω, X ω ∂P
    (∫ ω, bregmanLoss φ (X ω) m ∂P) = (∫ ω, φ (X ω) ∂P) - φ m := by
  intro m
  have hc : Integrable (fun ω => X ω - m) P := hX.sub (integrable_const m)
  have hφ : Integrable (fun ω => φ (X ω) - φ m) P := hφX.sub (integrable_const _)
  simp only [bregmanLoss]
  rw [integral_sub hφ (hc.const_mul _),integral_sub hφX (integrable_const _),
    integral_const_mul,integral_sub hX (integrable_const _)]
  simp [m]

/-- For the source quadratic function the divergence is exactly squared error. -/
theorem bregmanLoss_square (x y : ℝ) : bregmanLoss (fun z => z^2) x y = (x-y)^2 := by
  have h : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
  have hr := h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)
  unfold bregmanLoss rightSlope
  rw [hr]
  ring

end ProSto.Conditioning.ConvexArchive
