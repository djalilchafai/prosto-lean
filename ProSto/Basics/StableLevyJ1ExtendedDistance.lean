import ProSto.Basics.StableLevyJ1TimeChangeCost

/-! The genuine infimum over increasing homeomorphic time changes.
The extended-distance axioms are proved directly from inverse and composed
time changes; no convergence or tightness contract is assumed. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1EDist (f g : StableLevyJ1Time → ℝ) : ℝ≥0∞ :=
  ⨅ σ : StableLevyJ1TimeChange, stableLevyJ1Cost f g σ

theorem stableLevyJ1EDist_le_cost (f g : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) :
    stableLevyJ1EDist f g ≤ stableLevyJ1Cost f g σ := iInf_le _ σ

theorem stableLevyJ1EDist_self (f : StableLevyJ1Time → ℝ) : stableLevyJ1EDist f f = 0 := by
  apply le_antisymm _ bot_le
  exact (stableLevyJ1EDist_le_cost f f (OrderIso.refl _)).trans_eq (stableLevyJ1Cost_refl f)

theorem stableLevyJ1EDist_comm (f g : StableLevyJ1Time → ℝ) :
    stableLevyJ1EDist f g = stableLevyJ1EDist g f := by
  have h (f g : StableLevyJ1Time → ℝ) : stableLevyJ1EDist f g ≤ stableLevyJ1EDist g f := by
    apply le_iInf
    intro σ
    exact (stableLevyJ1EDist_le_cost f g σ.symm).trans_eq (stableLevyJ1Cost_inverse g f σ)
  exact le_antisymm (h f g) (h g f)

theorem stableLevyJ1EDist_triangle (f g h : StableLevyJ1Time → ℝ) :
    stableLevyJ1EDist f h ≤ stableLevyJ1EDist f g+stableLevyJ1EDist g h := by
  calc
    stableLevyJ1EDist f h ≤ ⨅ σ : StableLevyJ1TimeChange, ⨅ μ : StableLevyJ1TimeChange,
        stableLevyJ1Cost f g σ+stableLevyJ1Cost g h μ := by
      apply le_iInf
      intro σ
      apply le_iInf
      intro μ
      exact (stableLevyJ1EDist_le_cost f h (μ.trans σ)).trans (stableLevyJ1Cost_comp f g h σ μ)
    _ = stableLevyJ1EDist f g+stableLevyJ1EDist g h := by
      simp only [stableLevyJ1EDist,ENNReal.iInf_add,ENNReal.add_iInf]
      exact iInf_comm

theorem stableLevyJ1EDist_lt_iff (f g : StableLevyJ1Time → ℝ) (ε : ℝ≥0∞) :
    stableLevyJ1EDist f g < ε ↔ ∃ σ : StableLevyJ1TimeChange, stableLevyJ1Cost f g σ < ε :=
  iInf_lt_iff

end ProSto.Basics
