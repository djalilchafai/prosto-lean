import ProSto.Martingales.SourceFairWalkStoppedNonUI

/-!
# Fair walk stopped at `1`: the stopped martingale and `E(M_T) = 1`

Source: `ch-martingales.tex`, example lines 2005–2025.  Repair of the stage
`martingales-fair-walk-stopped-non-ui`: the endpoint additionally exports that
`M^T = (M_{T∧n})` is a martingale ("La martingale `M^T`") and that
`M_T = 1` a.s., so `E(M_T) = 1`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace ProSto.Martingales

theorem source_fair_walk_stopped_martingale_not_UI {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) :
    let M := fun n ω => simpleWalkPath ξ n ω + ((0 : ℤ) : ℝ)
    let F := Filtration.natural M
      (fun n => ((simpleWalkPath_measurable ξ hm n).add measurable_const).stronglyMeasurable)
    let T := hittingAfter M {((1 : ℤ) : ℝ)} 0
    Martingale M F P ∧ (∀ n, MemLp (M n) 2 P) ∧ (∀ ω, M 0 ω = 0) ∧ IsStoppingTime F T ∧
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ ∧
    Martingale (stoppedProcess M T) F P ∧
    (∀ᵐ ω ∂P, stoppedValue M T ω = 1) ∧ (∫ ω, stoppedValue M T ω ∂P) = 1 ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => stoppedProcess M T n ω) atTop (𝓝 1)) ∧
    (∀ n, ∫ ω, stoppedProcess M T n ω ∂P = 0) ∧
    ¬ UniformIntegrable (stoppedProcess M T) 1 P ∧
    (∀ p : ℝ, 1 < p →
      ¬ (⨆ n, ∫⁻ ω, ENNReal.ofReal (|stoppedProcess M T n ω| ^ p) ∂P) < ∞) ∧
    ¬ ∃ g : Ω → ℝ, Integrable g P ∧ ∀ n, ∀ᵐ ω ∂P, |stoppedProcess M T n ω| ≤ g ω := by
  intro M F T
  obtain ⟨hM, hL2, hM0, hT, hTfin, hET, hconv, hExp, hnotUI, hLp, hdom⟩ :=
    source_fair_walk_stopped_not_UI P ξ hm hi hl
  have hMT : Martingale (stoppedProcess M T) F P := by
    have h1 := hM.submartingale.stoppedProcess hT
    have h2 := hM.neg.submartingale.stoppedProcess hT
    refine martingale_iff.mpr ⟨?_, h1⟩
    have : stoppedProcess (-M) T = -stoppedProcess M T := rfl
    rw [this] at h2
    have h3 := h2.neg
    rwa [neg_neg] at h3
  have hval : ∀ᵐ ω ∂P, stoppedValue M T ω = 1 := by
    filter_upwards [hTfin] with ω hω
    have := hittingAfter_mem_set_of_ne_top (u := M) (s := {((1 : ℤ) : ℝ)}) (n := 0) hω
    change M (T ω).untopA ω ∈ _ at this
    simp only [stoppedValue]
    simpa using this
  have hint : ∫ ω, stoppedValue M T ω ∂P = 1 := by
    rw [integral_congr_ae hval]; simp
  exact ⟨hM, hL2, hM0, hT, hTfin, hET, hMT, hval, hint, hconv, hExp, hnotUI, hLp, hdom⟩

end ProSto.Martingales
