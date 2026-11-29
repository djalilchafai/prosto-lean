import ProSto.Brownian.ActualHilbertGaussianSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Interval

/-! Disjoint interval Hilbert subspaces for the source's independent unit-block
juxtaposition. Half-open indicators equal the printed closed indicators in L²;
they make the adjacent-interval decomposition exact in the Hilbert space. -/
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

abbrev ActualBrownianHilbert := Lp ℝ 2 (volume : Measure ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem brownian_volume_Ioc_finite (a b : ℝ) : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

instance actualBrownianHilbert_separable : SeparableSpace ActualBrownianHilbert := by infer_instance

def brownianIntervalVector (a b : ℝ) : ActualBrownianHilbert :=
  indicatorConstLp (μ := (volume : Measure ℝ)) 2 (measurableSet_Ioc : MeasurableSet (Ioc a b)) (brownian_volume_Ioc_finite a b) (1 : ℝ)

theorem brownianIntervalVector_closed (a b : ℝ) :
    brownianIntervalVector a b =
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 (measurableSet_Icc : MeasurableSet (Icc a b)) isCompact_Icc.measure_ne_top (1 : ℝ) := by
  exact (indicatorConstLp_inj (μ := (volume : Measure ℝ)) measurableSet_Ioc (brownian_volume_Ioc_finite a b) measurableSet_Icc isCompact_Icc.measure_ne_top
    (by norm_num : (1 : ℝ) ≠ 0)).mpr Ioc_ae_eq_Icc

theorem brownianIntervalVector_inner (a b c d : ℝ) :
    inner ℝ (brownianIntervalVector a b) (brownianIntervalVector c d) =
      max (min b d-max a c) 0 := by
  rw [brownianIntervalVector, brownianIntervalVector,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      (brownian_volume_Ioc_finite a b) (brownian_volume_Ioc_finite c d), Ioc_inter_Ioc, Real.volume_real_Ioc]

theorem brownianIntervalVector_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    brownianIntervalVector a b+brownianIntervalVector b c = brownianIntervalVector a c := by
  have hh := indicatorConstLp_disjoint_union (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc a b)) (measurableSet_Ioc : MeasurableSet (Ioc b c))
    (brownian_volume_Ioc_finite a b) (brownian_volume_Ioc_finite b c) (Ioc_disjoint_Ioc_of_le le_rfl) (1 : ℝ)
  simpa only [brownianIntervalVector, Ioc_union_Ioc_eq_Ioc hab hbc] using hh.symm

def brownianTimeVector (t : ℝ≥0) : ActualBrownianHilbert := brownianIntervalVector 0 t

def brownianUnitBlockVector (n : ℕ) (u : unitInterval) : ActualBrownianHilbert :=
  brownianIntervalVector n ((n : ℝ)+(u : ℝ))

theorem brownianTimeVector_inner (s t : ℝ≥0) :
    inner ℝ (brownianTimeVector s) (brownianTimeVector t) = min (s : ℝ) t := by
  rw [brownianTimeVector, brownianTimeVector, brownianIntervalVector_inner]
  simp only [max_self, sub_zero]
  exact max_eq_left (le_min (NNReal.coe_nonneg s) (NNReal.coe_nonneg t))

theorem brownianUnitBlockVector_inner (n : ℕ) (u v : unitInterval) :
    inner ℝ (brownianUnitBlockVector n u) (brownianUnitBlockVector n v) = min (u : ℝ) v := by
  rw [brownianUnitBlockVector, brownianUnitBlockVector, brownianIntervalVector_inner,
    ← add_min, max_self, add_sub_cancel_left]
  exact max_eq_left (le_min u.2.1 v.2.1)

theorem brownianUnitBlockVector_orthogonal (n m : ℕ) (hnm : n ≠ m) (u v : unitInterval) :
    inner ℝ (brownianUnitBlockVector n u) (brownianUnitBlockVector m v) = 0 := by
  wlog hlt : n < m generalizing n m u v
  · rw [real_inner_comm]
    exact this m n hnm.symm v u (by omega)
  rw [brownianUnitBlockVector, brownianUnitBlockVector, brownianIntervalVector_inner]
  have hnmR : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  apply max_eq_right
  have hi := min_le_left ((n : ℝ)+(u : ℝ)) ((m : ℝ)+(v : ℝ))
  have hj := le_max_right (n : ℝ) (m : ℝ)
  linarith [u.2.2]

/-- Actual unit pre-processes from the disjoint interval Hilbert subspaces. -/
def brownianActualUnitBlock (n : ℕ) (u : unitInterval) : PreBrownianNormalSample → ℝ :=
  actualHilbertGaussianVariable ActualBrownianHilbert (brownianUnitBlockVector n u)

/-- Auxiliary indicator process for identifying the law of the explicit juxtaposition. -/
def brownianAuxiliaryIndicatorProcess (t : ℝ≥0) : PreBrownianNormalSample → ℝ :=
  actualHilbertGaussianVariable ActualBrownianHilbert (brownianTimeVector t)

end ProSto.Brownian
