import Mathlib

/-! Exact source assertion from `ch-conditionnement.tex:claim-109-35`:
L¹ random variables are represented as equivalence classes modulo almost-sure
equality. Mathlib's `Lp` is a subgroup of `AEEqFun`, whose quotient relation is
a.e. equality; the theorem below exposes that identification for scalar L¹. -/

open MeasureTheory

namespace ProSto.Conditioning

/-- Two scalar L¹ elements are equal exactly when their function
representatives agree almost everywhere. -/
theorem source_L1_equality_iff_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : MeasureTheory.Lp ℝ 1 μ) :
    f = g ↔ (f : Ω → ℝ) =ᵐ[μ] (g : Ω → ℝ) := by
  constructor
  · intro h
    rw [h]
  · intro h
    apply Subtype.ext
    exact AEEqFun.ext h

end ProSto.Conditioning
