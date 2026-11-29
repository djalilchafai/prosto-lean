import Mathlib

/-! Finite-shift arithmetic for the signed extended-expectation convention.
Only finite real terms are subtracted: no infinity-minus-infinity expression
is introduced. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexSignedExtended_balance (U V : ℝ≥0∞) (p n : ℝ)
    (hp : 0≤p) (hn : 0≤n)
    (h : U+ENNReal.ofReal n=V+ENNReal.ofReal p) :
    U.toEReal=V.toEReal+((p-n : ℝ) : EReal) := by
  have he := congrArg ENNReal.toEReal h
  change (↑(U+ENNReal.ofReal n) : EReal)=↑(V+ENNReal.ofReal p) at he
  simp only [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left hp,max_eq_left hn] at he
  have hf := congrArg (fun z : EReal => z-(n : EReal)) he
  rw [EReal.add_sub_cancel_right,add_sub_assoc,←EReal.coe_sub] at hf
  exact hf

theorem sourceConvexSignedExtended_center (V : ℝ≥0∞) (d c r : ℝ)
    (hr : 0≤r) (hle : ENNReal.ofReal r≤V) (he : d-c= -r) :
    V.toEReal+(d : EReal)-(c : EReal)=(V-ENNReal.ofReal r).toEReal := by
  rw [ENNReal.toEReal_sub ENNReal.ofReal_ne_top hle]
  change (V : EReal)+(d : EReal)-(c : EReal)=(V : EReal)-(ENNReal.ofReal r : EReal)
  rw [EReal.coe_ennreal_ofReal,max_eq_left hr,add_sub_assoc,←EReal.coe_sub,he]
  simp [sub_eq_add_neg]

end ProSto.Conditioning
