import ProSto.Basics.StableUniversalityOriginalClusterBounds
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Actual affine normalization on the original space. Positive normalizers
are arbitrary: no asymptotic scale, centering, tightness or DOA condition is
added. Cluster probabilities transfer by proved deterministic inequalities. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableUniversalityNormalizedSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (stableUniversalityOriginalSum X n ω-b n)/a n

lemma stableUniversalityNormalizedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (a b : ℕ → ℝ) (n : ℕ) :
    Measurable (stableUniversalityNormalizedSum X a b n) :=
  ((Finset.measurable_sum _ (fun i _ => hm i)).sub_const _).div_const _

lemma stableUniversality_affine_interval {S t A e a b : ℝ} (ha : 0<a)
    (h : |S-t|≤A*e) :
    (S-b)/a∈Icc ((t-b)/a-(A/a)*e) ((t-b)/a+(A/a)*e) := by
  rw [show (t-b)/a-(A/a)*e=(t-b-A*e)/a by ring,
    show (t-b)/a+(A/a)*e=(t-b+A*e)/a by ring]
  rcases abs_le.mp h with ⟨hl,hu⟩
  exact ⟨(div_le_div_iff_of_pos_right ha).mpr (by linarith),
    (div_le_div_iff_of_pos_right ha).mpr (by linarith)⟩

lemma stableUniversality_affine_cluster_measure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S)
    (t A e a b δ : ℝ) (ha : 0<a) (hm : δ≤P.real {ω | |S ω-t|≤A*e}) :
    ENNReal.ofReal δ≤(P.map (fun ω => (S ω-b)/a))
      (Icc ((t-b)/a-(A/a)*e) ((t-b)/a+(A/a)*e)) := by
  rw [Measure.map_apply ((hS.sub_const b).div_const a) measurableSet_Icc]
  have he := ENNReal.ofReal_le_ofReal hm
  change ENNReal.ofReal δ≤ENNReal.ofReal ((P {ω | |S ω-t|≤A*e}).toReal) at he
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he.trans (measure_mono (fun ω hω => stableUniversality_affine_interval ha hω))

end ProSto.Basics
