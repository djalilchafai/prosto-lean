import ProSto.Brownian.WienerIntegralCompactCompletion

/-! Evaluation commutes with the continuous step-process completion.
Consequently its actual continuous-map representative is a same-space
modification of the scalar integral at every time on [0,T]. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

theorem sourceWienerCompactIntegral_eval (T : ℝ≥0) (t : Icc (0 : ℝ≥0) T) (f : SourceWienerHilbert) :
    (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P (sourceWienerCompactIntegral P B hB hBm T f) =
      sourceWienerIntegral P B hB (sourceWienerPast t f) := by
  let L := (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P
  refine sourceWienerStepIntegrand_dense.induction ?_ ?_ f
  · rintro x ⟨a,rfl⟩
    rw [sourceWienerCompactIntegral_step]
    apply Lp.ext
    have hc := (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL (sourceWienerCompactStepLp P B hB hBm T a)
    have ha := (sourceWienerCompactStep_memLp P B hB hBm T a).coeFn_toLp
    have hb := sourceWienerStepPath_ae P B hB hBm a t
    filter_upwards [hc,ha,hb] with ω hc ha hb
    change (sourceWienerCompactStepLp P B hB hBm T a : Ω → C(Icc (0 : ℝ≥0) T,ℝ)) ω = _ at ha
    rw [hc]
    change sourceWienerCompactStepLp P B hB hBm T a ω t = _
    rw [ha]
    exact hb
  · exact isClosed_eq (L.continuous.comp (sourceWienerCompactIntegral P B hB hBm T).continuous)
      ((sourceWienerIntegral P B hB).continuous.comp (sourceWienerPast t).continuous)

def sourceWienerCompactModification (f : SourceWienerHilbert) (T : ℝ≥0) (ω : Ω) : C(Icc (0 : ℝ≥0) T,ℝ) :=
  sourceWienerCompactIntegral P B hB hBm T f ω

theorem sourceWienerCompactModification_measurable (f : SourceWienerHilbert) (T : ℝ≥0) :
    Measurable (sourceWienerCompactModification P B hB hBm f T) := (Lp.stronglyMeasurable _).measurable

theorem sourceWienerCompactModification_ae (f : SourceWienerHilbert) (T : ℝ≥0) (t : Icc (0 : ℝ≥0) T) :
    (fun ω => sourceWienerCompactModification P B hB hBm f T ω t) =ᵐ[P]
      sourceWienerVariable P B hB (sourceWienerPast t f) := by
  have hc := (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL (sourceWienerCompactIntegral P B hB hBm T f)
  rw [sourceWienerCompactIntegral_eval P B hB hBm] at hc
  exact hc.symm

end ProSto.Brownian
