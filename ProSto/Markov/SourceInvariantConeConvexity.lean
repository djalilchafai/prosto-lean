import ProSto.Markov.SourceInvariantMeasureEquilibrium

/-! Positive combinations and normalization of actual invariant measures.
French Markov chapter lines 1707–1716. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem invariant_measure_positive_combination (K : E → E → ℝ≥0∞)
    (μ ν : Measure E) (hμ : chapterInvariantMeasure K μ) (hν : chapterInvariantMeasure K ν)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : 0<a+b) :
    chapterInvariantMeasure K (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) := by
  let A := ENNReal.ofReal a
  let B := ENNReal.ofReal b
  change chapterInvariantMeasure K (A • μ + B • ν)
  have he (s : Set E) : (A • μ + B • ν) s=A*μ s + B*ν s := by simp [Measure.add_apply,Measure.smul_apply]
  have hm : μ univ ≠ 0 := by simpa using hμ.1
  have hn : ν univ ≠ 0 := by simpa using hν.1
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hu := he univ
    rw [hz] at hu
    have hz' : A*μ univ=0 ∧ B*ν univ=0 := add_eq_zero.mp hu.symm
    have hA := (mul_eq_zero.mp hz'.1).resolve_right hm
    have hB := (mul_eq_zero.mp hz'.2).resolve_right hn
    have h1 := ENNReal.ofReal_eq_zero.mp hA
    have h2 := ENNReal.ofReal_eq_zero.mp hB
    linarith
  · intro x; rw [he]; exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hμ.2.1 x),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hν.2.1 x)⟩
  · intro y
    simp_rw [he,mul_add,mul_left_comm (K _ y) A,mul_left_comm (K _ y) B]
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,hμ.2.2 y,hν.2.2 y]

theorem invariant_laws_convex (K : E → E → ℝ≥0∞) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : chapterInvariantMeasure K μ) (hν : chapterInvariantMeasure K ν)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    let mix := ENNReal.ofReal a • μ + ENNReal.ofReal b • ν
    IsProbabilityMeasure mix ∧ chapterInvariantMeasure K mix := by
  intro mix
  refine ⟨⟨?_⟩,invariant_measure_positive_combination K μ ν hμ hν a b ha hb (by linarith)⟩
  simp [mix,Measure.add_apply,Measure.smul_apply,← ENNReal.ofReal_add ha hb,hab]

theorem invariant_measure_positive_multiple (K : E → E → ℝ≥0∞) (μ : Measure E)
    (hμ : chapterInvariantMeasure K μ) (a : ℝ) (ha : 0<a) :
    chapterInvariantMeasure K (ENNReal.ofReal a • μ) := by
  simpa using invariant_measure_positive_combination K μ μ hμ hμ a 0 ha.le le_rfl (by simpa)

theorem invariant_measure_finite_normalized_law (K : E → E → ℝ≥0∞) (μ : Measure E)
    (hμ : chapterInvariantMeasure K μ) :
    (Finite E → μ univ ≠ ⊤) ∧ (μ univ ≠ ⊤ →
      IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧ chapterInvariantMeasure K ((μ univ)⁻¹ • μ)) := by
  refine ⟨?_,finite_invariant_measure_normalization K μ hμ⟩
  intro hE
  letI := Fintype.ofFinite E
  have he := congrArg (fun ξ : Measure E => ξ univ) (Measure.sum_smul_dirac μ)
  change (Measure.sum (fun a => μ {a} • Measure.dirac a)) univ=μ univ at he
  rw [Measure.sum_apply _ MeasurableSet.univ] at he
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one,tsum_fintype] at he
  rw [←he]
  exact ENNReal.sum_ne_top.mpr fun x _ => hμ.2.1 x

end ProSto.Markov
