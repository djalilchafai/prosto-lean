import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! A generic L2-bound gives uniform L1 integrability on actual measures.
Used internally after moment estimates have been derived from the existing
intrinsic bracket; no such estimate is an assumption of a source SLLN. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_unifIntegrable_of_uniform_two {Ω ι : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (f : ι → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hb : ∀ i, eLpNorm (f i) 2 P ≤ C) :
    UnifIntegrable f 1 P := by
  apply unifIntegrable_iff'.2
  intro ε hε
  by_cases hεtop : ε=∞
  · subst ε
    exact ⟨1,one_pos,fun _ _ _ _ => le_top⟩
  · let δ : ℝ≥0∞ := (ε/(C+1))^2
    have hden : C+1 ≠ ∞ := by finiteness
    have hden0 : C+1 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) (le_add_left le_rfl))
    have hδ : 0 < δ := by
      apply pos_iff_ne_zero.mpr
      exact pow_ne_zero _ (ENNReal.div_pos hε.ne' hden).ne'
    refine ⟨δ,hδ,?_⟩
    intro i s hs hμ
    calc
      eLpNorm (f i) 1 (P.restrict s) ≤ eLpNorm (f i) 2 (P.restrict s) *
          (P.restrict s) univ ^ ((1 : ℝ)/2) := by
        have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) (f := f i) (p := 1) (q := 2)
          (by norm_num) (hf i).restrict
        convert hh using 1 <;> norm_num
      _ ≤ C*δ^((1 : ℝ)/2) := by
        apply mul_le_mul'
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb i)
        · rw [Measure.restrict_apply_univ]
          exact ENNReal.rpow_le_rpow hμ (by positivity)
      _ = C*(ε/(C+1)) := by
        dsimp [δ]
        rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
        norm_num
      _ ≤ (C+1)*(ε/(C+1)) := mul_le_mul' (le_add_of_nonneg_right (by positivity)) le_rfl
      _ = ε := ENNReal.mul_div_cancel hden0 hden

end
end ProSto.Martingales
