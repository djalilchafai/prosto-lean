import ProSto.Basics.StableUniversalitySincAtom
import ProSto.Basics.StableUniversalityFourierAverage

/-! Atomlessness from a primitive Fourier decay condition, proved by averaging.
This is a target-law consequence, not an assumption on original iid increments,
normalization, tightness, or a domain-of-attraction conclusion. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_fourier_zero_atom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : Tendsto (fun t : ℝ => ‖charFun μ t‖) atTop (𝓝 0))
    (hn : Tendsto (fun t : ℝ => ‖charFun μ t‖) atBot (𝓝 0)) : μ {0}=0 := by
  have h0 := stableUniversality_fourier_average_zero μ hp hn
  have hs := ((Complex.continuous_ofReal.tendsto _).comp (stableUniversality_sinc_integral_atom μ)).const_mul (2 : ℂ)
  have he : (fun n : ℕ => (2 : ℂ)*((∫ x, Real.sinc (((n : ℝ)+1)*x) ∂μ : ℝ) : ℂ))=
      (fun n : ℕ => ∫ t in Ioc (-1 : ℝ) 1, charFun μ (((n : ℝ)+1)*t)) :=
    funext (fun n => (stableUniversality_fourier_sinc_average μ n).symm)
  dsimp only [Function.comp_def] at hs
  rw [he] at hs
  have hz := tendsto_nhds_unique hs h0
  have hr : μ.real {0}=0 := by
    have hh := congrArg Complex.re hz
    norm_num at hh
    exact hh
  exact (ENNReal.toReal_eq_zero_iff (μ {0})).mp hr |>.resolve_right (measure_ne_top μ {0})

lemma stableUniversality_fourier_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : Tendsto (fun t : ℝ => ‖charFun μ t‖) atTop (𝓝 0))
    (hn : Tendsto (fun t : ℝ => ‖charFun μ t‖) atBot (𝓝 0)) : NullSingletonClass μ := by
  constructor
  intro a
  let ν := μ.map (fun x : ℝ => x+(-a))
  haveI : IsProbabilityMeasure ν := ⟨by
    change μ.map (fun x : ℝ => x+(-a)) Set.univ=1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp⟩
  have he (t : ℝ) : ‖charFun ν t‖=‖charFun μ t‖ := by
    rw [show ν=μ.map (fun x : ℝ => x+(-a)) from rfl, charFun_map_add_const,norm_mul]
    rw [Complex.norm_exp]
    simp
  have hv := stableUniversality_fourier_zero_atom ν (by simpa only [he] using hp) (by simpa only [he] using hn)
  rw [show ν=μ.map (fun x : ℝ => x+(-a)) from rfl,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at hv
  have hs : (fun x : ℝ => x+(-a)) ⁻¹' ({0} : Set ℝ)={a} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff]
    constructor <;> intro hx <;> linarith
  rwa [hs] at hv

end ProSto.Basics
