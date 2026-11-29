import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import ProSto.Martingales.SourceNearestNeighborBlockEvents

/-! A fair unit-step martingale started inside a bounded interval admits
both exponential roots on its original filtration, including with random start. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem source_signed_martingale_exponential {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (mart : Martingale X F P) (c : ℝ) (start : ∀ᵐ ω ∂P, |X 0 ω| ≤ c)
    (step : ∀ᵐ ω ∂P, ∀ n, X (n+1) ω-X n ω=1 ∨ X (n+1) ω-X n ω = -1)
    (θ r : ℝ) (hθ : 0≤θ) (hr : 0<r) (hroot : r+r⁻¹=2*Real.exp θ) :
    Martingale (fun n ω => Real.exp (Real.log r*X n ω-(n:ℝ)*θ)) F P := by
  let Y := fun n ω => Real.exp (Real.log r*X n ω-(n:ℝ)*θ)
  have adapted : StronglyAdapted F Y := fun n =>
    (((measurable_const.mul (mart.stronglyAdapted n).measurable).sub measurable_const).exp).stronglyMeasurable
  have bnd : ∀ᵐ ω ∂P, ∀ n : ℕ, |X n ω| ≤ c+n := by
    filter_upwards [start,step] with ω hstart hstep n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rcases hstep n with h|h <;> have hh := abs_add_le (X n ω) (X (n+1) ω-X n ω) <;>
        rw [show X n ω+(X (n+1) ω-X n ω)=X (n+1) ω by ring,h] at hh <;>
        norm_num only [abs_one,abs_neg,Nat.cast_succ] at * <;> linarith
  have hint (n : ℕ) : Integrable (Y n) P := by
    apply (integrable_const (Real.exp (|Real.log r| *(c+n)))).mono' ((adapted n).mono (F.le n)).aestronglyMeasurable
    filter_upwards [bnd] with ω h
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hh := le_abs_self (Real.log r*X n ω)
    rw [abs_mul] at hh
    linarith [mul_le_mul_of_nonneg_left (h n) (abs_nonneg (Real.log r)),mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤_) hθ]
  let κ := r/Real.exp θ-1
  apply martingale_of_condExp_sub_eq_zero_nat adapted hint
  intro n
  let H := fun ω => κ*Y n ω
  let D := X (n+1)-X n
  have diff : Y (n+1)-Y n =ᵐ[P] H*D := by
    filter_upwards [step] with ω h
    have fac : Y (n+1) ω = Y n ω * (Real.exp (Real.log r * D ω)/Real.exp θ) := by
      dsimp [Y,D]; rw [←Real.exp_sub,←Real.exp_add]
      congr 1; push_cast; ring
    change Y (n+1) ω-Y n ω=κ*Y n ω*D ω
    rw [fac]
    rcases h n with e|e
    · change D ω=1 at e
      rw [e,mul_one,Real.exp_log hr]; dsimp [κ]; ring
    · change D ω = -1 at e
      rw [e,mul_neg_one,Real.exp_neg,Real.exp_log hr]
      dsimp [κ]
      field_simp [hr.ne',(Real.exp_pos θ).ne']
      have rel := congrArg (fun t => t*r) hroot
      change (r+r⁻¹)*r=2*Real.exp θ*r at rel
      rw [add_mul,inv_mul_cancel₀ hr.ne'] at rel
      linear_combination Y n ω * rel
  have hprod : Integrable (H*D) P := ((hint _).sub (hint _)).congr diff
  have hD := condExp_sub (mart.integrable (n+1)) (mart.integrable n) (F n)
  rw [condExp_of_stronglyMeasurable (F.le n) (mart.stronglyAdapted n) (mart.integrable n)] at hD
  have hzero : P[D|F n] =ᵐ[P] 0 := by
    filter_upwards [hD,mart.condExp_ae_eq n.le_succ] with ω hs he
    simpa [D,he] using hs
  have hp := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.mul (adapted n))
    hprod ((mart.integrable _).sub (mart.integrable _))
  filter_upwards [condExp_congr_ae (m:=F n) diff,hp,hzero] with ω hg hh h0
  change P[H*D|F n] ω=H ω*P[D|F n] ω at hh
  rw [hg,hh]; change H ω*P[D|F n] ω=0; rw [h0]; simp

end ProSto.Martingales
