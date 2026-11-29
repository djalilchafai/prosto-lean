import ProSto.Poisson.SourcePoissonStoppingSigma
import ProSto.Poisson.PoissonDyadicUpperApproximation

/-! The countable strict dyadic cells in the printed upper approximation.
Past events localized to a cell belong to the natural past at its right edge,
including for possibly infinite stopping times. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonDyadicTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2^n

def poissonStoppingDyadicCell {Ω : Type*} (T : Ω → ℝ≥0∞) (n k : ℕ) : Set Ω :=
  {ω | (poissonDyadicTime n k : ℝ≥0∞) ≤ T ω ∧ T ω < (poissonDyadicTime n (k+1) : ℝ≥0∞)}

theorem poissonDyadicTime_mono (n : ℕ) : Monotone (poissonDyadicTime n) := by
  intro k l hkl
  exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)

theorem poissonStoppingDyadicCell_past
    {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T) (A : Set Ω)
    (hA : MeasurableSet[sourcePoissonStoppingSigma ℱ T hT] A) (n k : ℕ) :
    MeasurableSet[ℱ (poissonDyadicTime n (k+1))] (A ∩ poissonStoppingDyadicCell T n k) := by
  have hge : MeasurableSet[ℱ (poissonDyadicTime n k)]
      {ω | (poissonDyadicTime n k : ℝ≥0∞) ≤ T ω} := hT.measurableSet_ge _
  have hlt : MeasurableSet[ℱ (poissonDyadicTime n (k+1))]
      {ω | T ω < (poissonDyadicTime n (k+1) : ℝ≥0∞)} := hT.measurableSet_lt _
  have he : A ∩ poissonStoppingDyadicCell T n k =
      (A ∩ {ω | T ω ≤ (poissonDyadicTime n (k+1) : ℝ≥0∞)}) ∩
        {ω | (poissonDyadicTime n k : ℝ≥0∞) ≤ T ω} ∩
          {ω | T ω < (poissonDyadicTime n (k+1) : ℝ≥0∞)} := by
    ext ω
    simp only [poissonStoppingDyadicCell, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨⟨⟨h.1, h.2.2.le⟩, h.2.1⟩, h.2.2⟩
    · exact fun h => ⟨h.1.1.1, h.1.2, h.2⟩
  rw [he]
  exact ((hA.2 _).inter (ℱ.mono (poissonDyadicTime_mono n (Nat.le_succ k)) _ hge)).inter hlt

theorem poissonStoppingDyadicCell_disjoint {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) :
    Pairwise (Disjoint on (poissonStoppingDyadicCell T n)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro ω hk hl
  rcases lt_or_gt_of_ne hkl with hkl | hlk
  · have hgrid : (poissonDyadicTime n (k+1) : ℝ≥0∞) ≤ poissonDyadicTime n l := by
      exact_mod_cast poissonDyadicTime_mono n (show k+1 ≤ l by omega)
    exact (hk.2.trans_le (hgrid.trans hl.1)).false
  · have hgrid : (poissonDyadicTime n (l+1) : ℝ≥0∞) ≤ poissonDyadicTime n k := by
      exact_mod_cast poissonDyadicTime_mono n (show l+1 ≤ k by omega)
    exact (hl.2.trans_le (hgrid.trans hk.1)).false

theorem poissonStoppingDyadicCell_union {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) :
    (⋃ k : ℕ, poissonStoppingDyadicCell T n k) = {ω | T ω < ∞} := by
  ext ω
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.2.trans ENNReal.coe_lt_top
  · intro h
    let t := (T ω).toNNReal
    have he : (t : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal h.ne
    let k := Nat.floor (t * (2 : ℝ≥0)^n)
    have hk := (poissonDyadicUpper_cell n k t).mp rfl
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_, ?_⟩
    · rw [← he]
      exact ENNReal.coe_le_coe.mpr hk.1
    · rw [← he]
      exact ENNReal.coe_lt_coe.mpr hk.2

end ProSto.Poisson
