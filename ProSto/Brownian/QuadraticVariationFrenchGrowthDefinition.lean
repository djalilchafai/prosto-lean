import ProSto.Brownian.QuadraticVariationFourthMomentBound
import ProSto.Brownian.BmvarSourceQuadraticLimit

/-! Exact local finite fourth-moment O(h^(1+a)), a>0, reading of French570–573.
The local small-time integrability is part of the ordinary finite-expectation
big-O assertion; no all-time fourth-moment assumption is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def FrenchQvFourthMomentGrowth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ h : ℝ≥0, 0 < h → (h:ℝ) ≤ ε →
      MemLp (fun ω => X h ω-X 0 ω) 4 P ∧
      (∫ ω,|X h ω-X 0 ω|^4 ∂P) ≤ C*(h:ℝ)^(1+a)

theorem qv_fourth_growth_step_transfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (hs : ∀ s t : ℝ≥0, s ≤ t → IdentDistrib (fun ω => X t ω-X s ω)
      (fun ω => X (t-s) ω-X 0 ω) P P)
    (a C ε : ℝ)
    (hg : ∀ h : ℝ≥0, 0 < h → (h:ℝ) ≤ ε →
      MemLp (fun ω => X h ω-X 0 ω) 4 P ∧
      (∫ ω,|X h ω-X 0 ω|^4 ∂P) ≤ C*(h:ℝ)^(1+a))
    (s t : ℝ≥0) (hst : s < t) (he : (t:ℝ)-(s:ℝ) ≤ ε) :
    MemLp (fun ω => X t ω-X s ω) 4 P ∧
      (∫ ω,|X t ω-X s ω|^4 ∂P) ≤ C*((t:ℝ)-(s:ℝ))^(1+a) := by
  have ht : 0 < t-s := tsub_pos_iff_lt.mpr hst
  have hh := hg (t-s) ht (by simpa only [NNReal.coe_sub hst.le] using he)
  refine ⟨(hs s t hst.le).memLp_iff.mpr hh.1,?_⟩
  have hE := ((hs s t hst.le).comp (u := fun x : ℝ => |x|^4) (by fun_prop)).integral_eq
  dsimp only [Function.comp_def] at hE
  rw [hE]
  simpa only [NNReal.coe_sub hst.le] using hh.2

end ProSto.Brownian
