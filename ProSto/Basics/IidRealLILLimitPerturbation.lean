import Mathlib

/-! Extended-real oscillation limits are unchanged by a real error tending
to zero. No finiteness of the original limsup or liminf is assumed. -/

open Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_add_vanishing {T : Type*} (f : Filter T) [NeBot f]
    (u v : T → ℝ) (hv : Tendsto v f (𝓝 0)) :
    liminf (fun t => ((u t + v t : ℝ) : EReal)) f =
      liminf (fun t => (u t : EReal)) f ∧
    limsup (fun t => ((u t + v t : ℝ) : EReal)) f =
      limsup (fun t => (u t : EReal)) f := by
  have hvE : Tendsto (fun t => (v t : EReal)) f (𝓝 (0 : EReal)) :=
    EReal.tendsto_coe.mpr hv
  have hvi := hvE.liminf_eq
  have hvs := hvE.limsup_eq
  have hup := EReal.limsup_add_le (u := fun t => (u t : EReal))
    (v := fun t => (v t : EReal)) (f := f)
    (Or.inr (by rw [hvs]; simp)) (Or.inr (by rw [hvs]; simp))
  have hlo := EReal.le_limsup_add (u := fun t => (u t : EReal))
    (v := fun t => (v t : EReal)) (f := f)
  have hil := EReal.le_liminf_add (u := fun t => (u t : EReal))
    (v := fun t => (v t : EReal)) (f := f)
  have hiu := EReal.liminf_add_le (u := fun t => (v t : EReal))
    (v := fun t => (u t : EReal)) (f := f)
    (Or.inl (by rw [hvs]; simp)) (Or.inl (by rw [hvs]; simp))
  simp only [hvi, hvs, zero_add, add_zero] at hup hlo hil hiu
  have he : (fun t => ((u t + v t : ℝ) : EReal)) =
      (fun t => (u t : EReal)) + (fun t => (v t : EReal)) := by
    funext t
    exact EReal.coe_add _ _
  rw [he]
  exact ⟨le_antisymm (by simpa only [add_comm] using hiu) hil,
    le_antisymm hup hlo⟩

theorem iidRealLIL_same_limits_of_sub_tendsto_zero {T : Type*}
    (f : Filter T) [NeBot f] (u w : T → ℝ)
    (hw : Tendsto (fun t => w t - u t) f (𝓝 0)) :
    liminf (fun t => (w t : EReal)) f = liminf (fun t => (u t : EReal)) f ∧
    limsup (fun t => (w t : EReal)) f = limsup (fun t => (u t : EReal)) f := by
  have he : (fun t => u t + (w t - u t)) = w := by
    funext t
    ring
  have hh := iidRealLIL_add_vanishing f u (fun t => w t - u t) hw
  simp only [show ∀ t, u t + (w t - u t) = w t from fun t => congrFun he t] at hh
  exact hh

theorem iidRealLIL_bounded_mul_zero {T : Type*} (f : Filter T)
    (u r : T → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ᶠ t in f, |u t| ≤ C) (hr : Tendsto r f (𝓝 0)) :
    Tendsto (fun t => u t * r t) f (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun t => C * |r t|) f (𝓝 0) by
    simpa using tendsto_const_nhds.mul hr.abs)
  filter_upwards [hu] with t ht
  simpa only [Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_right ht (abs_nonneg (r t))

theorem iidRealLIL_eventually_bounded {T : Type*} (f : Filter T) [NeBot f]
    (u : T → ℝ)
    (hi : liminf (fun t => (u t : EReal)) f = -1)
    (hs : limsup (fun t => (u t : EReal)) f = 1) :
    ∀ᶠ t in f, |u t| ≤ 2 := by
  have hlo : ∀ᶠ t in f, (-2 : EReal) < (u t : EReal) :=
    eventually_lt_of_lt_liminf (by rw [hi]; norm_num)
  have hup : ∀ᶠ t in f, (u t : EReal) < (2 : EReal) :=
    eventually_lt_of_limsup_lt (by rw [hs]; norm_num)
  filter_upwards [hlo, hup] with t ht₁ ht₂
  have h₁ : (-2 : ℝ) < u t := by
    change ((-2 : ℝ) : EReal) < (u t : EReal) at ht₁
    exact EReal.coe_lt_coe_iff.mp ht₁
  have h₂ : u t < (2 : ℝ) := by
    change (u t : EReal) < ((2 : ℝ) : EReal) at ht₂
    exact EReal.coe_lt_coe_iff.mp ht₂
  exact abs_le.mpr ⟨h₁.le, h₂.le⟩

end ProSto.Basics
