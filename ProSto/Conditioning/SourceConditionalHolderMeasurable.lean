import ProSto.Conditioning.SourceConditionalHolderIntegrability
import ProSto.Conditioning.ConditionalLawSourceTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-exponent Holder for raw measurable real observations. The actual
joint conditional distribution is constructed on the same original space
from the accepted source theorem, with arbitrary conditioning subtribu.
Conditional moment/fiber identities are derived, never caller contracts. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_holder_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hmX : Measurable[mΩ] X) (hmY : Measurable[mΩ] Y)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|)
      (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY).abs ≤ᵐ[μ]
      fun ω => (sourceSignedConditionalCandidate μ B hB (fun ω => |X ω|^p)
        (@sourceHolder_power_integrable Ω mΩ μ X p hpq.pos hX) ω)^(1/p) *
        (sourceSignedConditionalCandidate μ B hB (fun ω => |Y ω|^q)
          (@sourceHolder_power_integrable Ω mΩ μ Y q hpq.symm.pos hY) ω)^(1/q) := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  have hcomap : MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω)
      (MeasurableSpace.comap ULift.down B)=B := by
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have hup : Measurable (ULift.up : Ω → ULift.{0} Ω) := by
    apply measurable_iff_comap_le.mpr
    rw [hcomap]
    exact hB
  let W : Ω → ℝ × ℝ := fun ω => (X ω,Y ω)
  have hW : Measurable W := hmX.prodMk hmY
  obtain ⟨K,hK,hj,_⟩ := conditionalLaw_source_theorem μ W (ULift.up : Ω → ULift.{0} Ω) hW hup
  letI : IsMarkovKernel K := hK
  have hi := (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY).abs
  have hx := @sourceHolder_power_integrable Ω mΩ μ X p hpq.pos hX
  have hy := @sourceHolder_power_integrable Ω mΩ μ Y q hpq.symm.pos hY
  have hprod := conditionalKernel_original_integrable_mean μ W (ULift.up : Ω → ULift.{0} Ω) hW hup K hj
    (fun z : ℝ × ℝ => |z.1*z.2|) ((measurable_fst.mul measurable_snd).abs.stronglyMeasurable) hi
  have hpowX := conditionalKernel_original_integrable_mean μ W (ULift.up : Ω → ULift.{0} Ω) hW hup K hj
    (fun z : ℝ × ℝ => |z.1|^p) ((measurable_fst.abs.pow measurable_const).stronglyMeasurable) hx
  have hpowY := conditionalKernel_original_integrable_mean μ W (ULift.up : Ω → ULift.{0} Ω) hW hup K hj
    (fun z : ℝ × ℝ => |z.2|^q) ((measurable_snd.abs.pow measurable_const).stronglyMeasurable) hy
  have hxFiber : ∀ᵐ ω ∂μ, Integrable (fun z : ℝ × ℝ => |z.1|^p) (K (ULift.up ω)) :=
    ae_of_ae_map hup.aemeasurable hpowX.1
  have hyFiber : ∀ᵐ ω ∂μ, Integrable (fun z : ℝ × ℝ => |z.2|^q) (K (ULift.up ω)) :=
    ae_of_ae_map hup.aemeasurable hpowY.1
  have ht := hprod.2
  have htx := hpowX.2
  have hty := hpowY.2
  rw [hcomap] at ht htx hty
  filter_upwards [hxFiber,hyFiber,ht,htx,hty,
    sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => |X ω*Y ω|) hi,
    sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => |X ω|^p) hx,
    sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => |Y ω|^q) hy]
    with ω hxf hyf ht htx hty he hex hey
  rw [he,hex,hey]
  change μ[(fun ω => |X ω*Y ω|) | B] ω ≤ _
  change μ[(fun ω => |X ω*Y ω|) | B] ω=_ at ht
  change μ[(fun ω => |X ω|^p) | B] ω=_ at htx
  change μ[(fun ω => |Y ω|^q) | B] ω=_ at hty
  rw [ht,htx,hty]
  have hxp : MemLp (Prod.fst : ℝ × ℝ → ℝ) (ENNReal.ofReal p) (K (ULift.up ω)) :=
    (integrable_norm_rpow_iff measurable_fst.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hpq.pos.le,Real.norm_eq_abs] using hxf)
  have hyp : MemLp (Prod.snd : ℝ × ℝ → ℝ) (ENNReal.ofReal q) (K (ULift.up ω)) :=
    (integrable_norm_rpow_iff measurable_snd.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hpq.symm.pos.le,Real.norm_eq_abs] using hyf)
  simpa only [Real.norm_eq_abs,abs_mul] using integral_mul_norm_le_Lp_mul_Lq hpq hxp hyp

end ProSto.Conditioning
