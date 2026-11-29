import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Countable product tightness, proved by coordinate compacts and an
actual summable union bound. This will be applied to finite-dimensional
extensions derived from the stable convolution semigroup. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_product_tight (S : Set (Measure (ℕ → ℝ)))
    (h : ∀ i : ℕ, IsTightMeasureSet {ν.map (fun x => x i) | ν ∈ S}) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  choose K hK hbound using fun i : ℕ =>
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i))
      (ε*(2⁻¹ : ℝ≥0∞)^(i+1))
        (ENNReal.mul_pos hε.ne' (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))
  let D : Set (ℕ → ℝ) := Set.pi Set.univ K
  have hD : IsCompact D := isCompact_univ_pi hK
  have he : Dᶜ = ⋃ i : ℕ, (fun x : ℕ → ℝ => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp [D,Set.mem_pi]
  have hw : (∑' i : ℕ, ε*(2⁻¹ : ℝ≥0∞)^(i+1)) = ε := by
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
    norm_num
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  refine ⟨D,hD,fun ν hν => ?_⟩
  rw [he]
  calc
    _ ≤ ∑' i : ℕ, ν ((fun x : ℕ → ℝ => x i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ = ∑' i : ℕ, (ν.map (fun x => x i)) ((K i)ᶜ) := by
      congr 1
      funext i
      rw [Measure.map_apply (measurable_pi_apply i) (hK i).measurableSet.compl]
    _ ≤ ∑' i : ℕ, ε*(2⁻¹ : ℝ≥0∞)^(i+1) :=
      ENNReal.tsum_le_tsum (fun i => hbound i _ ⟨ν,hν,rfl⟩)
    _ = ε := hw

end ProSto.Basics
