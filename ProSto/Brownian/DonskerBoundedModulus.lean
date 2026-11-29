import ProSto.Brownian.DonskerUniformUnitModulus
import ProSto.Brownian.DonskerBoundedProcessMoments

/-! Uniform modulus in probability for the actual bounded-increment
polygonal walks on every compact-scaled unit interval. All moment and path
regularity inputs to dyadic chaining are derived from the original data. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_bounded_uniform_unit_modulus {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hc : ∀ k, (∫ ω, X k ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |X k ω| ≤ B) (v : ℝ) (hv : 0 < v)
    (R : ℝ≥0) (η ε : ℝ≥0∞) (hη : 0 < η) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ,
      P {ω | ∃ s t : unitInterval, dist s t ≤ 1/(2 : ℝ)^J ∧
        η < edist (donskerWalk X v n (R*kolconUnitTime s) ω)
          (donskerWalk X v n (R*kolconUnitTime t) ω)} ≤ ε := by
  let F := fun n s ω => donskerWalk X v n (R*s) ω
  let c := ENNReal.ofReal ((3*B^4/v^2)*(R : ℝ)^2)
  have hcont (n : ℕ) (ω : Ω) : Continuous (fun s => F n s ω) :=
    (donskerWalk_continuous X v n ω).comp (continuous_const.mul continuous_id)
  have hmom (n : ℕ) (s t : ℝ≥0) :
      AEMeasurable (fun ω => edist (F n s ω) (F n t ω)^(4 : ℝ)) P := by
    have he : (fun ω => edist (F n s ω) (F n t ω)^(4 : ℝ)) =
        fun ω => ENNReal.ofReal ((F n s ω-F n t ω)^4) := by
      funext ω
      exact donsker_edist_even_pow _ _ 2
    rw [he]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((donskerWalk_measurable X hm v n (R*s)).sub
        (donskerWalk_measurable X hm v n (R*t))).pow_const 4).aemeasurable
  exact donsker_uniform_unit_modulus P F c ENNReal.ofReal_ne_top hcont hmom
    (donsker_bounded_scaled_moment P X hm hi hc B hB0 hB v hv R) η ε hη hε

end ProSto.Brownian
