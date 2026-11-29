import ProSto.Conditioning.SourceConditionalCauchySchwarzQuadratic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Rat

/-! Conditional Cauchy–Schwarz for the actual signed source candidate.
Countably many actual rational quadratic tests give one full event; density
and the quadratic discriminant handle ALL zero cases without division by a
conditional moment. No regular conditional law is assumed. -/
open MeasureTheory Filter
open scoped Topology
namespace ProSto.Conditioning

lemma sourceCauchySchwarz_of_rational_quadratic (a b c : ℝ)
    (hq : ∀ q : ℚ, 0 ≤ a+(2*(q:ℝ))*c+(q:ℝ)^2*b) : c^2 ≤ a*b := by
  have hall (t : ℝ) : 0 ≤ a+(2*t)*c+t^2*b :=
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) hq
  have hd := discrim_le_zero (a := b) (b := 2*c) (c := a) (fun t => by
    nlinarith [hall t])
  rw [discrim] at hd
  nlinarith

 theorem sourceSignedCandidate_cauchySchwarz
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (fun ω => (sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω)
      (hX.integrable_mul hY) ω)^2) ≤ᵐ[μ]
      fun ω => sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω *
        sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω := by
  letI : MeasurableSpace Ω := mΩ
  have hq (q : ℚ) := sourceSignedCandidate_quadratic_form_nonneg μ B hB X Y hX hY (q:ℝ)
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  exact sourceCauchySchwarz_of_rational_quadratic _ _ _ hω

end ProSto.Conditioning
