import ProSto.Brownian.DonskerFiniteDimensional

/-! The finite-variance tightness reduction uses genuinely bounded centered
truncations of the original increments. Their higher moments are derived
from this bound, never required of the original increments. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerCutoff (m : ℕ) : ℝ := (m : ℝ)+1

def donskerTruncate (m : ℕ) (x : ℝ) : ℝ := if |x| ≤ donskerCutoff m then x else 0

theorem donskerCutoff_pos (m : ℕ) : 0 < donskerCutoff m := by
  unfold donskerCutoff
  positivity

theorem donskerTruncate_measurable (m : ℕ) : Measurable (donskerTruncate m) :=
  measurable_id.piecewise (measurableSet_le measurable_id.abs measurable_const) measurable_const

theorem donskerTruncate_bound (m : ℕ) (x : ℝ) : |donskerTruncate m x| ≤ donskerCutoff m := by
  unfold donskerTruncate
  split_ifs with h
  · exact h
  · simpa only [abs_zero] using (donskerCutoff_pos m).le

def donskerCenteredTruncate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  donskerTruncate m (X n ω) - ∫ z, donskerTruncate m (X 0 z) ∂P

def donskerCenteredTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ := X n ω - donskerCenteredTruncate P X m n ω

theorem donskerCenteredTruncate_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (m n : ℕ) :
    Measurable (donskerCenteredTruncate P X m n) :=
  ((donskerTruncate_measurable m).comp (hm n)).sub_const _

theorem donskerCenteredTruncate_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    |donskerCenteredTruncate P X m n ω| ≤ 2*donskerCutoff m := by
  have hh : |∫ z, donskerTruncate m (X 0 z) ∂P| ≤ donskerCutoff m := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := P)
        (Eventually.of_forall fun z => show ‖donskerTruncate m (X 0 z)‖ ≤ donskerCutoff m by
          simpa only [Real.norm_eq_abs] using donskerTruncate_bound m (X 0 z))
  exact (abs_sub _ _).trans (by linarith [donskerTruncate_bound m (X n ω)])

theorem donskerCenteredTruncate_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (m n : ℕ) (p : ℝ≥0∞) : MemLp (donskerCenteredTruncate P X m n) p P := by
  apply MemLp.of_bound (donskerCenteredTruncate_measurable P X hm m n).aestronglyMeasurable
    (2*donskerCutoff m)
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs] using donskerCenteredTruncate_bound P X m n ω

theorem donskerCenteredTruncate_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (m n : ℕ) :
    IdentDistrib (donskerCenteredTruncate P X m n) (donskerCenteredTruncate P X m 0) P P :=
  (heq n).comp (u := fun x => donskerTruncate m x - ∫ z, donskerTruncate m (X 0 z) ∂P)
    ((donskerTruncate_measurable m).sub_const _)

theorem donskerCenteredTruncate_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (m : ℕ) :
    iIndepFun (donskerCenteredTruncate P X m) P :=
  hi.comp (fun _ x => donskerTruncate m x - ∫ z, donskerTruncate m (X 0 z) ∂P)
    (fun _ => (donskerTruncate_measurable m).sub_const _)

theorem donskerCenteredTruncate_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (m n : ℕ) :
    (∫ ω, donskerCenteredTruncate P X m n ω ∂P) = 0 := by
  rw [(donskerCenteredTruncate_identDistrib P X heq m n).integral_eq]
  have ht : Integrable (fun ω => donskerTruncate m (X 0 ω)) P :=
    (MemLp.of_bound ((donskerTruncate_measurable m).comp (hm 0)).aestronglyMeasurable
      (donskerCutoff m) (Eventually.of_forall fun ω => by
        simpa only [Function.comp_def, Real.norm_eq_abs] using donskerTruncate_bound m (X 0 ω)) : MemLp _ 1 P).integrable (by norm_num)
  unfold donskerCenteredTruncate
  rw [integral_sub ht (integrable_const _)]
  simp

end ProSto.Brownian
