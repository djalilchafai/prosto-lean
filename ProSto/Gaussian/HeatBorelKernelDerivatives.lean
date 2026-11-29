import ProSto.Gaussian.HeatBorelGaussianEnvelope
import ProSto.Gaussian.HeatSourceEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual first and second ordinary derivatives of the kernel integrands.
They will be integrated against bounded measurable inputs after local
integrable envelopes have been derived. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Gaussian

def heatBorelSpatialDerivative {n : ℕ} (t : ℝ) (z v : HeatBorelSpace n) : ℝ :=
  -(inner ℝ z v)/t * sourceHeatKernel n t z

def heatBorelSpatialSecond {n : ℕ} (t : ℝ) (z v : HeatBorelSpace n) : ℝ :=
  ((inner ℝ z v)^2/t^2 - ‖v‖^2/t) * sourceHeatKernel n t z

def heatBorelTimeDerivative {n : ℕ} (t : ℝ) (z : HeatBorelSpace n) : ℝ :=
  (‖z‖^2/(2*t^2)-(n:ℝ)/(2*t))*sourceHeatKernel n t z

theorem heatBorelKernel_hasDerivAt_line {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) :
    HasDerivAt (fun q : ℝ => sourceHeatKernel n t (z+q•v))
      (heatBorelSpatialDerivative t (z+r•v) v) r := by
  have hl : HasDerivAt (fun q : ℝ => z+q•v) v r :=
    by simpa using ((hasDerivAt_id r).smul_const v).const_add z
  have hh := ((hl.norm_sq.neg.div_const (2*t)).exp).const_mul ((2*Real.pi*t)^(-(n:ℝ)/2))
  convert hh using 1
  · rfl
  · dsimp [heatBorelSpatialDerivative,sourceHeatKernel]
    field_simp <;> ring

theorem heatBorelSpatialDerivative_hasDerivAt_line {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) :
    HasDerivAt (fun q : ℝ => heatBorelSpatialDerivative t (z+q•v) v)
      (heatBorelSpatialSecond t (z+r•v) v) r := by
  have hi : HasDerivAt (fun q : ℝ => inner ℝ (z+q•v) v) (‖v‖^2) r := by
    convert ((hasDerivAt_id r).mul_const (‖v‖^2)).const_add (inner ℝ z v) using 1
    · funext q
      simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,id_eq]
    · simp only [one_mul]
  have hh := (hi.neg.div_const t).mul (heatBorelKernel_hasDerivAt_line t ht z v r)
  convert hh using 1
  · rfl
  · dsimp [heatBorelSpatialSecond,heatBorelSpatialDerivative]
    ring

theorem heatBorelKernel_hasDerivAt_time (n : ℕ) (t : ℝ) (ht : 0<t) (z : HeatBorelSpace n) :
    HasDerivAt (fun s : ℝ => sourceHeatKernel n s z) (heatBorelTimeDerivative t z) t :=
  sourceHeatKernel_hasDerivAt_time n t ht z

theorem heatBorelKernel_dimension_zero (t : ℝ) (z : HeatBorelSpace 0) : sourceHeatKernel 0 t z=1 := by
  have he : z=0 := Subsingleton.elim _ _
  simp [sourceHeatKernel,he]
end ProSto.Gaussian
