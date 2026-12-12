import ProSto.Poisson.CtmcActualJumpEndpointEvents

/-! Algebraic identification of the derived holding and exit laws with the
literal generator Q(x,y)=lambda(x)(P(x,y)-1_(x=y)). -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceCtmcGenerator (rate : E → ℝ) (K : E → E → ℝ≥0∞) (x y : E) : ℝ :=
  rate x * ((K x y).toReal - if y = x then 1 else 0)

theorem sourceCtmcGenerator_exit_rate (rate : E → ℝ) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    - sourceCtmcGenerator rate K x x = (sourceCtmcExitSuccess K hK x : ℝ) * rate x := by
  change -(rate x * ((K x x).toReal - if x = x then 1 else 0)) =
    (1 - (K x x).toReal) * rate x
  simp only [ite_true]
  ring

theorem sourceCtmcGenerator_diagonal_zero_iff (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    sourceCtmcGenerator rate K x x = 0 ↔ K x x = 1 := by
  have hle : K x x ≤ 1 := by rw [← hK x]; exact ENNReal.le_tsum x
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  simp only [sourceCtmcGenerator, ite_true]
  constructor
  · intro h
    have hreal : (K x x).toReal = 1 := by
      have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt (hr x))
      linarith
    have he := congrArg ENNReal.ofReal hreal
    simpa only [ENNReal.ofReal_toReal htop,ENNReal.ofReal_one] using he
  · intro h
    simp [h]

theorem sourceCtmcGenerator_diagonal_ne_zero_iff (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    sourceCtmcGenerator rate K x x ≠ 0 ↔ K x x < 1 := by
  rw [ne_eq,sourceCtmcGenerator_diagonal_zero_iff rate hr K hK x]
  exact ne_iff_lt_iff_le.mpr (by rw [← hK x]; exact ENNReal.le_tsum x)

theorem sourceCtmcGenerator_exit_destination (rate : E → ℝ) (hr : ∀ x, 0 < rate x)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E)
    (hx : K x x < 1) (y : E) (hxy : y ≠ x) :
    sourceCtmcDiscreteExitMeasure K x {y} =
      ENNReal.ofReal (- sourceCtmcGenerator rate K x y / sourceCtmcGenerator rate K x x) := by
  rw [sourceCtmcDiscreteExitMeasure_singleton]
  have hrow : sourceCtmcDiscreteExitRow K x y ≤ 1 := by
    rw [← sourceCtmcDiscreteExitRow_sum K hK x hx]
    exact ENNReal.le_tsum y
  have hreal : (sourceCtmcDiscreteExitRow K x y).toReal =
      (K x y).toReal / (1 - (K x x).toReal) := by
    simp only [sourceCtmcDiscreteExitRow,ite_eq_right hxy,ENNReal.toReal_div]
    rw [ENNReal.toReal_sub_of_le hx.le ENNReal.one_ne_top,ENNReal.toReal_one]
  have hdiag : (K x x).toReal < 1 := by
    have htop := ne_top_of_le_ne_top ENNReal.one_ne_top hx.le
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hx
  have hquot : - sourceCtmcGenerator rate K x y / sourceCtmcGenerator rate K x x =
      (sourceCtmcDiscreteExitRow K x y).toReal := by
    rw [hreal]
    simp only [sourceCtmcGenerator,ite_eq_right hxy,ite_true,sub_zero]
    have hd : (K x x).toReal - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hdiag)
    have hd' : 1 - (K x x).toReal ≠ 0 := ne_of_gt (sub_pos.mpr hdiag)
    field_simp [ne_of_gt (hr x), hd, hd']
    <;> ring
  rw [hquot,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hrow)]

end ProSto.Poisson
