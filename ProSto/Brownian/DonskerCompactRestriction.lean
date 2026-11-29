import ProSto.Brownian.DonskerPolygonalMaximum

/-! Actual compact-horizon restrictions and their supremum norms. They
retain the compact-open topology of the trajectory space and turn uniform
path approximation into measurable original-space events. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Martingales
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerHorizonPath (R : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(Icc (0 : ℝ≥0) R, ℝ) :=
  w.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem donskerHorizonPath_continuous (R : ℝ≥0) : Continuous (donskerHorizonPath R) := by
  exact ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩

def donskerHorizonWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ)
    (R : ℝ≥0) (ω : Ω) : C(Icc (0 : ℝ≥0) R, ℝ) := donskerHorizonPath R (donskerPath X v n ω)

theorem donskerHorizonWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (v : ℝ) (n : ℕ) (R : ℝ≥0) :
    Measurable (donskerHorizonWalk X v n R) :=
  (donskerHorizonPath_continuous R).measurable.comp (donskerPath_measurable X hm v n)

theorem donskerHorizonWalk_maximum_bound {Ω : Type*} (X : ℕ → Ω → ℝ)
    (v : ℝ) (n : ℕ) (R : ℝ≥0) (ω : Ω) :
    ‖donskerHorizonWalk X v n R ω‖ ≤
      doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|)
        ⌊(n : ℝ)*(R : ℝ)⌋₊ ω / Real.sqrt ((n : ℝ)*v) := by
  have hnonneg : 0 ≤ doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|)
      ⌊(n : ℝ)*(R : ℝ)⌋₊ ω :=
    (abs_nonneg (centeredIncrementPartialSum X 0 ω)).trans
      (doobSource_coordinate_le_maximum (fun j ω => |centeredIncrementPartialSum X j ω|)
        ω 0 _ (Nat.zero_le _))
  apply (ContinuousMap.norm_le _ (div_nonneg hnonneg (Real.sqrt_nonneg _))).mpr
  intro t
  exact donskerWalk_compact_maximum_bound X v n R t.val t.property.2 ω

end ProSto.Brownian
