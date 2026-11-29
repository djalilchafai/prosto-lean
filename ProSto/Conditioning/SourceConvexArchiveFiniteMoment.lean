import ProSto.Conditioning.SourceConditionalJensen
import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! Finite-moment prerequisite for the convex generalization mentioned in
conditioning663–664. Integrability of phi of the actual conditional mean is
derived, not assumed. This does not close the archive's extended-moment domain
or assert convex-loss minimization at the mean. -/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_conditional_moment_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ univ φ) (hX : Integrable X P)
    (hφX : Integrable (fun ω => φ (X ω)) P) :
    Integrable (fun ω => φ (sourceSignedConditionalCandidate P B hB X hX ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  let S := sourceSignedConditionalCandidate P B hB X hX
  let T := sourceSignedConditionalCandidate P B hB (fun ω => φ (X ω)) hφX
  have hS : Integrable S P := (sourceSignedCandidate_properties P B hB X hX).2.1
  have hT : Integrable T P := (sourceSignedCandidate_properties P B hB _ hφX).2.1
  have hc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨a,b,hlower,hsup⟩ := sourceJensen_countable_affine_envelope φ hφ
  have hL : Integrable (fun ω => a 0*S ω+b 0) P :=
    (hS.const_mul (a 0)).add (integrable_const (b 0))
  apply (hL.norm.add hT.norm).mono' (hc.comp_aestronglyMeasurable hS.aestronglyMeasurable)
  filter_upwards [sourceSignedCandidate_jensen P B hB X φ hφ hX hφX] with ω hupper
  have hl := hlower 0 (S ω)
  change φ (S ω) ≤ T ω at hupper
  change ‖φ (S ω)‖ ≤ ‖a 0*S ω+b 0‖+‖T ω‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hneg := neg_abs_le (a 0*S ω+b 0)
    have hnonneg := abs_nonneg (T ω)
    linarith
  · have hpos := le_abs_self (T ω)
    have hnonneg := abs_nonneg (a 0*S ω+b 0)
    linarith

end ProSto.Conditioning
