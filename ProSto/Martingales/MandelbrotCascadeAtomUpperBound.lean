import ProSto.Martingales.MandelbrotCascadeAtomFiniteSupport
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A bounded nontrivial smoothing law forces a mean-one weight to be constant.
This is an intermediate probability-law lemma, not a cascade source endpoint. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem cascadeAtomAverageLaw_upper_bound (δ : Measure ℝ) [IsProbabilityMeasure δ]
    (b : ℝ) (h : ∀ᵐ x ∂cascadeAtomAverageLaw δ, x ≤ b) : ∀ᵐ x ∂δ, x ≤ b := by
  have htail : cascadeAtomAverageLaw δ (Ioi b)=0 := by
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp
  have hprod : δ (Ioi b)*δ (Ioi b) ≤ 0 := by
    calc
      _ = δ.prod δ (Ioi b ×ˢ Ioi b) := (Measure.prod_prod _ _).symm
      _ ≤ δ.prod δ ((fun z : ℝ × ℝ => (z.1+z.2)/2) ⁻¹' Ioi b) := by
        apply measure_mono
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        change b<(x+y)/2
        change b<x at hx
        change b<y at hy
        linarith
      _ = cascadeAtomAverageLaw δ (Ioi b) := by
        rw [cascadeAtomAverageLaw,Measure.map_apply (by fun_prop) measurableSet_Ioi]
      _ = 0 := htail
  have hzero : δ (Ioi b)=0 := by
    have hh := le_antisymm hprod bot_le
    simpa only [mul_eq_zero,or_self] using hh
  rw [ae_iff]
  convert hzero using 2
  ext x
  simp

theorem cascadeAtomProductLaw_weight_upper_bound (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (b : ℝ)
    (hb : 0<b) (hμb : μ {b}≠0)
    (h : ∀ᵐ x ∂cascadeAtomProductLaw ν μ, x≤b) : ∀ᵐ w ∂ν, w≤1 := by
  have htail : cascadeAtomProductLaw ν μ (Ioi b)=0 := by
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp
  have hprod : ν (Ioi 1)*μ {b} ≤ 0 := by
    calc
      _ = ν.prod μ (Ioi 1 ×ˢ {b}) := (Measure.prod_prod _ _).symm
      _ ≤ ν.prod μ ((fun z : ℝ × ℝ => z.1*z.2) ⁻¹' Ioi b) := by
        apply measure_mono
        rintro ⟨w,z⟩ ⟨hw,hz⟩
        have hz : z=b := hz
        subst z
        change b<w*b
        change 1<w at hw
        nlinarith
      _ = cascadeAtomProductLaw ν μ (Ioi b) := by
        rw [cascadeAtomProductLaw,Measure.map_apply (by fun_prop) measurableSet_Ioi]
      _ = 0 := htail
  have hzero : ν (Ioi 1)=0 := by
    have hh := le_antisymm hprod bot_le
    exact (mul_eq_zero.mp hh).resolve_right hμb
  rw [ae_iff]
  convert hzero using 2
  ext x
  simp

theorem cascadeAtomLaw_no_atoms (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνpos : ∀ᵐ w ∂ν, 0<w) (hνI : Integrable id ν)
    (hνmean : (∫ w,w ∂ν)=1) (hνnc : ¬ (∀ᵐ w ∂ν, w=1))
    (hμmean : 0 < ∫ x,x ∂μ)
    (hfix : μ=cascadeAtomAverageLaw (cascadeAtomProductLaw ν μ)) :
    ∀ x : ℝ, μ {x}=0 := by
  intro x
  by_contra hx
  obtain ⟨b,hb,hAE⟩ := cascadeAtomBounds_top_atom_of_smoothing_atom ν μ hνpos hfix ⟨x,hx⟩
  have hbpos : 0<b := by
    by_contra hn
    have hh : ∀ᵐ x ∂μ, x≤0 := hAE.mono (fun x hx => hx.trans (le_of_not_gt hn))
    exact (not_le_of_gt hμmean) (integral_nonpos_of_ae hh)
  have hu : ∀ᵐ w ∂ν, w≤1 := cascadeAtomProductLaw_weight_upper_bound ν μ b hbpos hb
    (cascadeAtomAverageLaw_upper_bound _ b (by rwa [← hfix]))
  apply hνnc
  have hh := (integral_eq_iff_of_ae_le hνI (integrable_const (1:ℝ)) hu).mp
    (by simpa using hνmean)
  exact hh

end ProSto.Martingales
