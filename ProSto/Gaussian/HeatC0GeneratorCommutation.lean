import ProSto.Gaussian.HeatC0UniformCore

/-! Genuine generator-domain stability under time evolution and translations. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Operator_commute (n : ℕ) (s t : ℝ≥0) (f : HeatC0Space n) :
    heatC0Operator n s (heatC0Operator n t f) = heatC0Operator n t (heatC0Operator n s f) := by
  have hs := congrArg (fun L : HeatC0Space n →L[ℝ] HeatC0Space n => L f)
    (heatC0Operator_semigroup n s t)
  have ht := congrArg (fun L : HeatC0Space n →L[ℝ] HeatC0Space n => L f)
    (heatC0Operator_semigroup n t s)
  rw [add_comm t s] at ht
  exact hs.symm.trans ht

theorem HeatC0GeneratorHasValue.evolve {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (t : ℝ≥0) :
    HeatC0GeneratorHasValue (heatC0Operator n t f) (heatC0Operator n t g) := by
  have hh := (heatC0Operator n t).continuous.tendsto g |>.comp hg
  unfold HeatC0GeneratorHasValue
  convert hh using 1
  funext s
  simp only [Function.comp_apply,map_smul,map_sub,heatC0Operator_commute n s t]

/-- Translation as a contraction linear operator; no operator-norm continuity
of the map from the displacement into operators is asserted. -/
def heatC0TranslationOperator {n : ℕ} (y : HeatGeneratorSpace n) :
    HeatC0Space n →L[ℝ] HeatC0Space n :=
  LinearMap.mkContinuous
    { toFun := heatC0Translate y
      map_add' := heatC0Translate_add y
      map_smul' := by
        intro a f
        apply ZeroAtInftyContinuousMap.ext
        intro x
        rfl }
    1 (fun f => by simpa using heatC0Translate_norm_le y f)

theorem heatC0Operator_translation_commute {n : ℕ} (t : ℝ≥0)
    (y : HeatGeneratorSpace n) (f : HeatC0Space n) :
    heatC0Operator n t (heatC0Translate y f) = heatC0Translate y (heatC0Operator n t f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  simp only [heatC0Operator_apply,heatC0Action_apply,heatC0Translate_apply,sourceHeatTestAction]
  congr 1
  funext z
  congr 1
  abel

theorem HeatC0GeneratorHasValue.translate {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (y : HeatGeneratorSpace n) :
    HeatC0GeneratorHasValue (heatC0Translate y f) (heatC0Translate y g) := by
  have hh := (heatC0TranslationOperator y).continuous.tendsto g |>.comp hg
  unfold HeatC0GeneratorHasValue
  convert hh using 1
  · funext t
    change (t:ℝ)⁻¹ • (heatC0Operator n t (heatC0Translate y f)-heatC0Translate y f) =
      heatC0TranslationOperator y ((t:ℝ)⁻¹ • (heatC0Operator n t f-f))
    rw [map_smul,map_sub]
    exact congrArg (fun h : HeatC0Space n => (t:ℝ)⁻¹ • (h-heatC0Translate y f))
      (heatC0Operator_translation_commute t y f)
  · rfl

end ProSto.Gaussian
