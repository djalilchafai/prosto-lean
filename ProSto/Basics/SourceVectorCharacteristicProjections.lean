import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The two Cramér–Wold footnote identities and the separate joint-law
factorization in ch-rappels.tex lines 425–430 and 436–438. -/
open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace ProSto.Basics

theorem source_unit_direction_projection {Ω : Type*} {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) (ht : ‖t‖=1) (ω : Ω) :
    (Submodule.span ℝ {t}).starProjection (X ω) = inner ℝ t (X ω) • t := by
  simp [Submodule.starProjection_singleton,ht]

theorem source_normalized_projection_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (hm : Measurable X)
    (t : EuclideanSpace ℝ (Fin d)) (ht : t≠0) :
    charFun (P.map X) t = charFun (P.map (fun ω => inner ℝ (‖t‖⁻¹ • t) (X ω))) ‖t‖ := by
  rw [charFun_apply,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp [real_inner_smul_left,real_inner_comm (X ω) t,Complex.ofReal_mul,norm_ne_zero_iff.mpr ht]

/-- The L² product realization of a pair allows the two original coordinates
to have different Euclidean dimensions. All pairs of real frequencies are tested. -/
theorem source_independent_iff_joint_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d e : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → EuclideanSpace ℝ (Fin e))
    (hm : Measurable X) (hy : Measurable Y) :
    IndepFun X Y P ↔ ∀ s t,
      charFun (P.map (fun ω => toLp 2 (X ω,Y ω))) (toLp 2 (s,t)) =
        charFun (P.map X) s * charFun (P.map Y) t := by
  rw [indepFun_iff_charFun_prod hm.aemeasurable hy.aemeasurable]
  exact ⟨fun h s t => h (toLp 2 (s,t)),fun h z => h z.ofLp.1 z.ofLp.2⟩

end ProSto.Basics
