import ProSto.Martingales.MartingaleCltFullSourceTheorem
import ProSto.Martingales.DoobBracketMonotoneConvergence

/-! Positive-variance source normalization. Only time zero is modified so
that the principal martingale CLT's scale is positive at every index. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω]

def boundedMartingaleCltScale (v : ℝ) (n : ℕ) : ℝ :=
  if n=0 then Real.sqrt v else Real.sqrt (n : ℝ)*Real.sqrt v

theorem boundedMartingaleCltScale_pos (v : ℝ) (hv : 0<v) (n : ℕ) :
    0<boundedMartingaleCltScale v n := by
  unfold boundedMartingaleCltScale
  split_ifs with hn
  · exact Real.sqrt_pos.mpr hv
  · exact mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)) (Real.sqrt_pos.mpr hv)

theorem boundedMartingaleCltScale_tendsto (v : ℝ) (hv : 0<v) :
    Tendsto (boundedMartingaleCltScale v) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply (Filter.Tendsto.atTop_mul_const (Real.sqrt_pos.mpr hv) hs).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [boundedMartingaleCltScale,show n≠0 by omega]

theorem boundedMartingaleCltScale_sq (v : ℝ) (hv : 0≤v) (n : ℕ) (hn : n≠0) :
    (boundedMartingaleCltScale v n)^2=(n : ℝ)*v := by
  simp only [boundedMartingaleCltScale,ite_eq_right hn,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt hv]

theorem boundedMartingaleClt_normalized_bracket (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (M : ℕ → Ω → ℝ) (v : ℝ) (hv : 0<v)
    (hV : ∀ᵐ ω ∂P,Tendsto (fun n => ProSto.Martingales.obliqueBracket ℱ P M n ω/(n : ℝ)) atTop (𝓝 v)) :
    TendstoInMeasure P (fun n ω => ProSto.Martingales.obliqueBracket ℱ P M n ω/
      (boundedMartingaleCltScale v n)^2) atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((ProSto.Martingales.measurable_obliqueBracket ℱ M n).div_const _).aestronglyMeasurable
  · filter_upwards [hV] with ω hω
    have ht := hω.div_const v
    have hh : v/v=1 := div_self hv.ne'
    rw [hh] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [boundedMartingaleCltScale_sq v hv.le n (by omega),div_mul_eq_div_div]

end ProSto.Markov
