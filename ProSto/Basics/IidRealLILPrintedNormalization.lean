import ProSto.Basics.IidRealLILOriginalSpace
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Both printed ±σ LIL limits with denominator sqrt(2n log log n),
from the accepted variance-normalized original-space iid LIL.
Finite-index totalized logarithms and zero denominators are retained. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_printed_scale_identity (S v : ℝ) (hv : 0 < v) (n : ℕ) :
    S / Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) =
      Real.sqrt v * (S / Real.sqrt (2*v*(n:ℝ)*Real.log (Real.log (n:ℝ)))) := by
  have hs : Real.sqrt (2*v*(n:ℝ)*Real.log (Real.log (n:ℝ))) =
      Real.sqrt v * Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) := by
    rw [show 2*v*(n:ℝ)*Real.log (Real.log (n:ℝ)) =
      v*(2*(n:ℝ)*Real.log (Real.log (n:ℝ))) by ring,Real.sqrt_mul hv.le]
  rw [hs]
  have hn : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (Real.sqrt v*(Real.sqrt v)⁻¹)*
      (S*(Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))))⁻¹) := by
      rw [mul_inv_cancel₀ hn,one_mul]
    _ = _ := by ring

theorem iidRealLIL_printed_limits_of_normalized (S : ℕ → ℝ) (v : ℝ) (hv : 0 < v)
    (h : liminf (fun n => ((S n / Real.sqrt (2*v*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop = -1 ∧
      limsup (fun n => ((S n / Real.sqrt (2*v*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop = 1) :
    liminf (fun n => ((S n / Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
        -(Real.sqrt v : ℝ) ∧
      limsup (fun n => ((S n / Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
        (Real.sqrt v : ℝ) := by
  have he (n : ℕ) : ((S n / Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal) =
      (Real.sqrt v : EReal)*((S n / Real.sqrt (2*v*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal) := by
    rw [← EReal.coe_mul]
    exact congrArg (fun x : ℝ => (x:EReal)) (iidRealLIL_printed_scale_identity (S n) v hv n)
  simp_rw [he]
  rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (by exact_mod_cast (Real.sqrt_nonneg v)) (by simp),
    EReal.limsup_const_mul_of_nonneg_of_ne_top (by exact_mod_cast (Real.sqrt_nonneg v)) (by simp),h.1,h.2]
  simp

theorem iidRealLIL_original_space_printed_normalization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0;P]) :
    ∀ᵐ ω ∂P,
      liminf (fun n => (((∑ k ∈ Finset.range n, X k ω) /
        Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
          -(Real.sqrt (Var[X 0;P]) : ℝ) ∧
      limsup (fun n => (((∑ k ∈ Finset.range n, X k ω) /
        Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
          (Real.sqrt (Var[X 0;P]) : ℝ) := by
  filter_upwards [iidRealLIL_original_space P X hm hi heq hL2 hc hv] with ω hω
  exact iidRealLIL_printed_limits_of_normalized (fun n => ∑ k ∈ Finset.range n, X k ω) _ hv hω

end ProSto.Basics
