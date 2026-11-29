import ProSto.Martingales.LpBoundedSourceMomentBridge

/-!
# Real maximal dominator for `martborLp`

Source: `ch-martingales.tex:martborLp`, lines 1977–1999. The extended Doob
maximum has finite Lᵖ norm by the maximal inequality. Its real representative
is measurable and Lᵖ; convergent paths are bounded, so it dominates all
coordinates and the terminal limit. This stage records precisely the passage
from the extended supremum to the source's real-valued dominator.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The real representative of the extended absolute running maximum. -/
noncomputable def lpSourceMaximalReal {Ω : Type*} (M : ℕ → Ω → ℝ) : Ω → ℝ :=
  fun ω => (doobMaximalProcessENN (fun n ω => |M n ω|) ω).toReal

/-- The source maximal Lᵖ estimate supplies a real Lᵖ dominator for the
sequence and its AE limit, without assuming bounded paths everywhere. -/
theorem lpBounded_maximal_real_dominates
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hAbs : StronglyAdapted ℱ (fun n ω => |M n ω|))
    (p : ℝ) (L : Ω → ℝ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hMax : MemLp (doobMaximalProcessENN (fun n ω => |M n ω|))
      (ENNReal.ofReal p) μ) :
    MemLp (lpSourceMaximalReal M) (ENNReal.ofReal p) μ ∧
      (∀ ω, 0 ≤ lpSourceMaximalReal M ω) ∧
      (∀ᵐ ω ∂μ, (∀ n, |M n ω| ≤ lpSourceMaximalReal M ω) ∧
        |L ω| ≤ lpSourceMaximalReal M ω) := by
  let E := doobMaximalProcessENN (fun n ω => |M n ω|)
  have hEMeas : Measurable E := measurable_doobMaximalProcessENN ℱ _ hAbs
  have hSMeas : Measurable (lpSourceMaximalReal M) :=
    ENNReal.measurable_toReal.comp hEMeas
  have hMem : MemLp (lpSourceMaximalReal M) (ENNReal.ofReal p) μ := by
    apply hMax.mono'_enorm hSMeas.aestronglyMeasurable
    filter_upwards with ω
    change ‖(E ω).toReal‖ₑ ≤ E ω
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨hMem, fun _ => ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hAE] with ω hω
  obtain ⟨C, hC⟩ := hω.abs.isBoundedUnder_le.bddAbove_range
  have hCnonneg : 0 ≤ C := (abs_nonneg (M 0 ω)).trans (hC (Set.mem_range_self 0))
  have hmaxle (n : ℕ) : doobFiniteMaximum (fun n ω => |M n ω|) n ω ≤ C := by
    induction n with
    | zero => exact hC (Set.mem_range_self 0)
    | succ n ih => exact max_le ih (hC (Set.mem_range_self (n + 1)))
  have hEfinite : E ω ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro n
    exact ENNReal.ofReal_le_ofReal (max_le hCnonneg (hmaxle n))
  have hFiniteGe (n : ℕ) : |M n ω| ≤ doobFiniteMaximum (fun n ω => |M n ω|) n ω := by
    cases n with
    | zero => rfl
    | succ n => exact le_max_right _ _
  have hDom (n : ℕ) : |M n ω| ≤ lpSourceMaximalReal M ω := by
    have hENN : ENNReal.ofReal |M n ω| ≤ E ω := by
      exact (ENNReal.ofReal_le_ofReal ((hFiniteGe n).trans (le_max_right _ _))).trans
        (le_iSup_of_le n le_rfl)
    have hReal := ENNReal.toReal_mono hEfinite hENN
    simpa [lpSourceMaximalReal, E, ENNReal.toReal_ofReal (abs_nonneg _)] using hReal
  exact ⟨hDom, le_of_tendsto hω.abs (Filter.Eventually.of_forall hDom)⟩

end ProSto.Martingales
