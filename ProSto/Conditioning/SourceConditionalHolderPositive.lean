import ProSto.Conditioning.ConditionalLawSourceTheorem
import ProSto.Conditioning.SourcePositiveConditionalBasicProperties
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Conditional Holder for the actual positive source construction, with
finite conjugate exponents and no input moment restriction. The auxiliary
joint conditional distribution is CONSTRUCTED from the accepted original-
space standard-Borel theorem; no law/kernel contract is an input, and the
conditioning sigma-algebra is arbitrary. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_holder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V) (p q : ℝ) (hpq : p.HolderConjugate q) :
    sourcePositiveConditionalCandidate μ B hB (fun ω => U ω*V ω) (hU.mul hV) ≤ᵐ[μ]
      fun ω => (sourcePositiveConditionalCandidate μ B hB (fun ω => (U ω)^p) (hU.pow_const p) ω)^(1/p) *
        (sourcePositiveConditionalCandidate μ B hB (fun ω => (V ω)^q) (hV.pow_const q) ω)^(1/q) := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  have hcomap : MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω)
      (MeasurableSpace.comap ULift.down B) = B := by
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have hup : Measurable (ULift.up : Ω → ULift.{0} Ω) := by
    apply measurable_iff_comap_le.mpr
    rw [hcomap]
    exact hB
  let W : Ω → ℝ≥0∞ × ℝ≥0∞ := fun ω => (U ω,V ω)
  obtain ⟨K,hK,hj,hu,hpos,hbounded,hmean⟩ :=
    conditionalLaw_source_theorem μ W (ULift.up : Ω → ULift.{0} Ω) (hU.prodMk hV) hup
  letI : IsMarkovKernel K := hK
  have ht := hpos (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1*z.2) (measurable_fst.mul measurable_snd)
  have hx := hpos (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1^p) (measurable_fst.pow_const p)
  have hy := hpos (fun z : ℝ≥0∞ × ℝ≥0∞ => z.2^q) (measurable_snd.pow_const q)
  rw [hcomap] at ht hx hy
  filter_upwards [ht,hx,hy,
    sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun ω => U ω*V ω) (hU.mul hV),
    sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun ω => (U ω)^p) (hU.pow_const p),
    sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun ω => (V ω)^q) (hV.pow_const q)]
    with ω ht hx hy he hex hey
  rw [he,hex,hey]
  change μ⁻[(fun ω => U ω*V ω) | B] ω ≤ _
  change μ⁻[(fun ω => U ω*V ω) | B] ω = _ at ht
  change μ⁻[(fun ω => (U ω)^p) | B] ω = _ at hx
  change μ⁻[(fun ω => (V ω)^q) | B] ω = _ at hy
  rw [ht,hx,hy]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq (K (ULift.up ω)) hpq
    measurable_fst.aemeasurable measurable_snd.aemeasurable

end ProSto.Conditioning
