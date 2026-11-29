import ProSto.Brownian.WienerIntegralCompletion

/-! Actual interval and ordered-step evaluations of the completed source
integral. Closed and half-open interval integrands represent the same L²
class, including equal endpoints. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem sourceWienerTimeMeasure_Icc_finite (s t : ℝ≥0) :
    sourceWienerTimeMeasure (Icc (s : ℝ) t) ≠ ∞ := by
  have hle : sourceWienerTimeMeasure (Icc (s : ℝ) t) ≤ (volume : Measure ℝ) (Icc (s : ℝ) t) :=
    Measure.restrict_le_self _
  apply ne_top_of_le_ne_top _ hle
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

def sourceWienerClosedInterval (s t : ℝ≥0) : SourceWienerHilbert :=
  indicatorConstLp 2 measurableSet_Icc (sourceWienerTimeMeasure_Icc_finite s t) (1 : ℝ)

theorem sourceWienerClosedInterval_eq (s t : ℝ≥0) :
    sourceWienerClosedInterval s t = sourceWienerInterval s t := by
  letI : NullSingletonClass sourceWienerTimeMeasure := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Ici 0))
    infer_instance
  exact ((indicatorConstLp_inj (μ := sourceWienerTimeMeasure) measurableSet_Ioc
    (sourceWienerTimeMeasure_Ioc_finite s t) measurableSet_Icc (sourceWienerTimeMeasure_Icc_finite s t)
    (by norm_num : (1 : ℝ) ≠ 0)).mpr Ioc_ae_eq_Icc).symm

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerIntegral_closed_interval_ae {s t : ℝ≥0} (hst : s ≤ t) :
    sourceWienerIntegral P B hB (sourceWienerClosedInterval s t) =ᵐ[P] fun ω => B t ω-B s ω := by
  rw [sourceWienerClosedInterval_eq]
  exact sourceWienerIntegral_interval_ae P B hB hst

/-- The exact source formula on every finite ordered partition. This is
proved for arbitrary finite interval families, so refinements and zero
coefficients are harmless. -/
theorem sourceWienerIntegral_actual_step_formula {ι : Type*} (F : Finset ι)
    (a : ι → ℝ) (s t : ι → ℝ≥0) (hst : ∀ i ∈ F,s i ≤ t i) :
    sourceWienerIntegral P B hB (∑ i ∈ F,a i • sourceWienerInterval (s i) (t i)) =ᵐ[P]
      fun ω => ∑ i ∈ F,a i * (B (t i) ω-B (s i) ω) := by
  rw [map_sum]
  simp only [map_smul]
  have hterm (i : F) :
      ((a i • sourceWienerIntegral P B hB (sourceWienerInterval (s i) (t i)) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω => a i * (B (t i) ω-B (s i) ω) :=
    (Lp.coeFn_smul _ _).trans ((sourceWienerIntegral_interval_ae P B hB (hst i i.prop)).fun_comp (fun x => a i*x))
  filter_upwards [Lp.coeFn_fun_finsetSum F (fun i => a i • sourceWienerIntegral P B hB (sourceWienerInterval (s i) (t i))),
    ae_all_iff.mpr hterm] with ω hsum hω
  rw [hsum]
  exact Finset.sum_congr rfl (fun i hi => hω ⟨i,hi⟩)

end ProSto.Brownian
