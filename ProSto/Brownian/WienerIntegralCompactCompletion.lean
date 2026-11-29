import ProSto.Brownian.WienerIntegralCompactStepLp

/-! Complete the actual continuous step processes in L²(Ω; C([0,T])).
The preceding source Doob estimate proves the norm bound; it is not an
assumed maximal-control interface. Compact evaluation will identify this
continuous representative with the original scalar L² integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

def sourceWienerCompactStepLinear (T : ℝ≥0) :
    SourceWienerStepCoefficients →ₗ[ℝ] Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P where
  toFun := sourceWienerCompactStepLp P B hB hBm T
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(sourceWienerCompactStep_memLp P B hB hBm T (a+b)).coeFn_toLp,
      (sourceWienerCompactStep_memLp P B hB hBm T a).coeFn_toLp,
      (sourceWienerCompactStep_memLp P B hB hBm T b).coeFn_toLp,
      Lp.coeFn_add (sourceWienerCompactStepLp P B hB hBm T a) (sourceWienerCompactStepLp P B hB hBm T b)] with ω hab ha hb hs
    change sourceWienerCompactStepLp P B hB hBm T (a+b) ω = _ at hab
    change sourceWienerCompactStepLp P B hB hBm T a ω = _ at ha
    change sourceWienerCompactStepLp P B hB hBm T b ω = _ at hb
    rw [hs]
    change _ = sourceWienerCompactStepLp P B hB hBm T a ω+sourceWienerCompactStepLp P B hB hBm T b ω
    rw [hab,ha,hb]
    apply ContinuousMap.ext
    intro t
    simp [sourceWienerCompactStep,sourceWienerStepPath,map_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(sourceWienerCompactStep_memLp P B hB hBm T (c • a)).coeFn_toLp,
      (sourceWienerCompactStep_memLp P B hB hBm T a).coeFn_toLp,
      Lp.coeFn_smul c (sourceWienerCompactStepLp P B hB hBm T a)] with ω hca ha hs
    change sourceWienerCompactStepLp P B hB hBm T (c • a) ω = _ at hca
    change sourceWienerCompactStepLp P B hB hBm T a ω = _ at ha
    change sourceWienerCompactStepLp P B hB hBm T (c • a) ω = (c • sourceWienerCompactStepLp P B hB hBm T a) ω
    rw [hca,hs]
    change _ = c • sourceWienerCompactStepLp P B hB hBm T a ω
    rw [ha]
    apply ContinuousMap.ext
    intro t
    simp [sourceWienerCompactStep,sourceWienerStepPath,map_smul]

def sourceWienerCompactIntegral (T : ℝ≥0) :
    SourceWienerHilbert →L[ℝ] Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P :=
  (sourceWienerCompactStepLinear P B hB hBm T).extendOfNorm sourceWienerStepIntegrand

theorem sourceWienerCompactIntegral_step (T : ℝ≥0) (a : SourceWienerStepCoefficients) :
    sourceWienerCompactIntegral P B hB hBm T (sourceWienerStepIntegrand a) =
      sourceWienerCompactStepLp P B hB hBm T a :=
  LinearMap.extendOfNorm_eq sourceWienerStepIntegrand_dense
    ⟨2,sourceWienerCompactStepLp_norm_le P B hB hBm T⟩ a

end ProSto.Brownian
