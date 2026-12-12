import ProSto.Brownian.WienerIntegralTimeHilbert
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual restriction of deterministic L² integrands. This is multiplication
by an interval indicator, constructed directly on representatives. -/
open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def sourceWienerRestrict (s : Set ℝ) (hs : MeasurableSet s) (f : SourceWienerHilbert) : SourceWienerHilbert :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

theorem sourceWienerRestrict_ae (s : Set ℝ) (hs : MeasurableSet s) (f : SourceWienerHilbert) :
    sourceWienerRestrict s hs f =ᵐ[sourceWienerTimeMeasure] s.indicator f := MemLp.coeFn_toLp _

def sourceWienerRestrictLinear (s : Set ℝ) (hs : MeasurableSet s) :
    SourceWienerHilbert →ₗ[ℝ] SourceWienerHilbert where
  toFun := sourceWienerRestrict s hs
  map_add' f g := by
    apply Lp.ext
    filter_upwards [sourceWienerRestrict_ae s hs (f+g),sourceWienerRestrict_ae s hs f,
      sourceWienerRestrict_ae s hs g,Lp.coeFn_add f g,
      Lp.coeFn_add (sourceWienerRestrict s hs f) (sourceWienerRestrict s hs g)] with x hfg hf hg ha hb
    rw [hfg,hb]
    simp only [Pi.add_apply]
    rw [hf,hg]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      exact ha
    · simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [sourceWienerRestrict_ae s hs (c • f),sourceWienerRestrict_ae s hs f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (sourceWienerRestrict s hs f)] with x hcf hf ha hb
    change sourceWienerRestrict s hs (c • f) x = (c • sourceWienerRestrict s hs f) x
    rw [hcf,hb]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hf]
    by_cases hx : x ∈ s <;> simp [hx,ha]

theorem sourceWienerRestrict_norm_le (s : Set ℝ) (hs : MeasurableSet s) (f : SourceWienerHilbert) :
    ‖sourceWienerRestrict s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [sourceWienerRestrict_ae s hs f] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

def sourceWienerRestrictCLM (s : Set ℝ) (hs : MeasurableSet s) :
    SourceWienerHilbert →L[ℝ] SourceWienerHilbert :=
  (sourceWienerRestrictLinear s hs).mkContinuous 1 (fun f => by
    change ‖sourceWienerRestrict s hs f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using sourceWienerRestrict_norm_le s hs f)

def sourceWienerPast (t : ℝ≥0) : SourceWienerHilbert →L[ℝ] SourceWienerHilbert :=
  sourceWienerRestrictCLM (Ioc (0 : ℝ) t) measurableSet_Ioc

theorem sourceWienerPast_ae (t : ℝ≥0) (f : SourceWienerHilbert) :
    sourceWienerPast t f =ᵐ[sourceWienerTimeMeasure] (Ioc (0 : ℝ) t).indicator f :=
  sourceWienerRestrict_ae _ measurableSet_Ioc f

theorem sourceWienerPast_time (s t : ℝ≥0) :
    sourceWienerPast s (sourceWienerTimeVector t) = sourceWienerTimeVector (min s t) := by
  apply Lp.ext
  filter_upwards [sourceWienerPast_ae s (sourceWienerTimeVector t),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
      (hμs := sourceWienerTimeMeasure_Ioc_finite 0 t) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
      (hμs := sourceWienerTimeMeasure_Ioc_finite 0 (min s t)) (c := (1 : ℝ))] with x hp ht hm
  change sourceWienerTimeVector t x = _ at ht
  change sourceWienerTimeVector (min s t) x = _ at hm
  simp only [NNReal.coe_zero] at ht hm
  rw [hp,hm]
  by_cases hx : x ∈ Ioc (0 : ℝ) s
  · rw [indicator_of_mem hx]
    change sourceWienerTimeVector t x = _
    rw [ht]
    simp only [NNReal.coe_zero,NNReal.coe_min,mem_Ioc,le_min_iff] at *
    by_cases hxt : x ≤ (t : ℝ) <;> simp [Set.indicator,hx.1,hx.2,hxt]
  · rw [indicator_of_notMem hx]
    have hn : x ∉ Ioc (0 : ℝ) (min s t : ℝ≥0) := fun h => hx ⟨h.1,h.2.trans (by exact_mod_cast min_le_left s t)⟩
    exact (indicator_of_notMem hn _).symm

end ProSto.Brownian
