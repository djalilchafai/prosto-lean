import ProSto.Brownian.WienerIntegralCompactModification
import ProSto.Brownian.KolmogorovHorizonGluing

/-! Glue the constructed continuous compact-interval integral modifications.
The accepted gluing lemma is used only for its countable overlap argument;
its Hölder conclusion is instantiated vacuously with exponent zero. No
Kolmogorov moment criterion or target modification is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

def sourceWienerScaledCompactPoint (n : ℕ) (u : unitInterval) : Icc (0 : ℝ≥0) (kolconHorizon n) :=
  ⟨kolconScaleTime n u,⟨by positivity,kolconScaleTime_le n u⟩⟩

theorem sourceWienerScaledCompactPoint_continuous (n : ℕ) : Continuous (sourceWienerScaledCompactPoint n) :=
  Continuous.subtype_mk (kolconScaleTime_continuous n) _

include hBm in
theorem sourceWiener_continuous_modification_exists (f : SourceWienerHilbert) :
    ∃ Z : ℝ≥0 → Ω → ℝ,(∀ t,Measurable (Z t)) ∧
      (∀ ω,Continuous (fun t => Z t ω)) ∧
      (∀ t,Z t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) := by
  let Y : ℕ → unitInterval → Ω → ℝ := fun n u ω => sourceWienerCompactModification P B hB hBm f
    (kolconHorizon n) ω (sourceWienerScaledCompactPoint n u)
  have hm (n : ℕ) (u : unitInterval) : Measurable (Y n u) :=
    (ContinuousMap.measurable_eval _).comp (sourceWienerCompactModification_measurable P B hB hBm f _)
  have hc (n : ℕ) (ω : Ω) : Continuous (fun u => Y n u ω) :=
    (sourceWienerCompactModification P B hB hBm f _ ω).continuous.comp (sourceWienerScaledCompactPoint_continuous n)
  have he (n : ℕ) (u : unitInterval) : Y n u =ᵐ[P]
      sourceWienerVariable P B hB (sourceWienerPast (kolconScaleTime n u) f) :=
    sourceWienerCompactModification_ae P B hB hBm f _ (sourceWienerScaledCompactPoint n u)
  have hh (n : ℕ) : ∀ᵐ ω ∂P,∀ γ : ℝ,0 < γ → γ < (0 : ℝ) →
      ∃ C : ℝ≥0,HolderWith C γ.toNNReal (fun u => Y n u ω) := by
    filter_upwards with ω
    intro γ hγ hγ0
    exact (lt_asymm hγ hγ0).elim
  obtain ⟨Z,hZm,hZc,hZe,hZHolder⟩ := kolcon_glue_unit_modifications P
    (fun t => sourceWienerVariable P B hB (sourceWienerPast t f)) 0 Y hm hc he hh
  exact ⟨Z,hZm,hZc,hZe⟩

end ProSto.Brownian
