import ProSto.Martingales.LpBoundedSourceSharpMaximalBound

/-!
# Full source theorem `martborLp`

Source: `ch-martingales.tex:martborLp`, lines 1940–2000. This endpoint
includes both original alternatives, starts from the actual uniform finite
absolute pth moments, and concludes AE/Lᵖ convergence, Lᵖ membership of the
literal pathwise absolute supremum, its sharp terminal-moment bound, and the
monotone moment limit/supremum identity. Every analytical step is assembled
from the source-proof stages; none of the conclusions is assumed.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The real maximal representative equals the literal real supremum on
the derived AE bounded-path event. -/
theorem lpSource_maximalReal_ae_eq_sup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ)
    (hDom : ∀ᵐ ω ∂μ, ∀ n, |M n ω| ≤ lpSourceMaximalReal M ω) :
    lpSourceMaximalReal M =ᵐ[μ] (fun ω => ⨆ n, |M n ω|) := by
  filter_upwards [hDom] with ω hω
  have hBdd : BddAbove (Set.range fun n => |M n ω|) :=
    ⟨lpSourceMaximalReal M ω, by rintro _ ⟨n, rfl⟩; exact hω n⟩
  have hSupNonneg : 0 ≤ ⨆ n, |M n ω| :=
    (abs_nonneg (M 0 ω)).trans (le_ciSup hBdd 0)
  have hMax (n : ℕ) : doobFiniteMaximum (fun n ω => |M n ω|) n ω ≤ ⨆ n, |M n ω| := by
    induction n with
    | zero => exact le_ciSup hBdd 0
    | succ n ih => exact max_le ih (le_ciSup hBdd (n + 1))
  apply le_antisymm
  · change (⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum (fun n ω => |M n ω|) n ω))).toReal ≤ _
    rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
    apply ciSup_le
    intro n
    rw [ENNReal.toReal_ofReal (le_max_left 0 _)]
    exact max_le hSupNonneg (hMax n)
  · exact ciSup_le hω

/-- The original bounded-in-Lᵖ theorem, including both process cases and all
its conclusions. The finite extended moment supremum is the non-totalized
meaning of the source's uniform Lᵖ bound. -/
theorem martingale_or_positive_submartingale_Lp_bounded_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ L : Ω → ℝ, MemLp L (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal p) μ) atTop (𝓝 0) ∧
      MemLp (fun ω => ⨆ n, |M n ω|) (ENNReal.ofReal p) μ ∧
      (∫ ω, (⨆ n, |M n ω|) ^ p ∂μ) ≤
        (p / (p - 1)) ^ p * ∫ ω, |L ω| ^ p ∂μ ∧
      Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |L ω| ^ p ∂μ)) ∧
      Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ) ∧
      (∫ ω, |L ω| ^ p ∂μ) = ⨆ n, ∫ ω, |M n ω| ^ p ∂μ := by
  obtain ⟨hSub, hAbs⟩ := lpSource_submartingale_and_abs ℱ M hCase
  obtain ⟨L, hL, hAE, hLp, hS, hDom, hMoment, hMono, hSup⟩ :=
    lpBounded_source_convergence ℱ M hCase p hp hBound
  have hEq := lpSource_maximalReal_ae_eq_sup M (hDom.mono fun _ h => h.1)
  have hInt (n : ℕ) : Integrable (fun ω => |M n ω| ^ p) μ := by
    have hMn := hS.mono' (hSub.integrable n).aestronglyMeasurable
      (hDom.mono fun ω h => by simpa [Real.norm_eq_abs] using h.1 n)
    have hp0 : 0 < p := by linarith
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hMn.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hSharp := lpSource_sharp_maximal_bound_of_moment_limit ℱ M hAbs L p hp
    hS hInt hMono hMoment
  refine ⟨L, hL, hAE, hLp, hS.ae_eq hEq, ?_, hMoment, hMono, hSup⟩
  have hEqPow : (fun ω => lpSourceMaximalReal M ω ^ p) =ᵐ[μ]
      (fun ω => (⨆ n, |M n ω|) ^ p) := hEq.mono fun ω h => congrArg (fun x : ℝ => x ^ p) h
  rwa [integral_congr_ae hEqPow] at hSharp

end ProSto.Martingales
