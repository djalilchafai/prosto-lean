import ProSto.Martingales.SimpleWalkAEOneStepRepresentation

/-!
# The finite increment-history filtration of the source simple walk

Source: `ch-martingales.tex:martrepr`. The past-and-last factorization and
independence used in the two-point proof are derived from the actual increment
history and mutual independence, not exposed as assumptions on the martingale.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- First n increments, matching the source filtration at time n. -/
def simpleWalkIncrementHistory (Z : ℕ → Ω → ℝ) (n : ℕ) : Ω → Fin n → ℝ :=
  fun ω i => Z i.val ω

theorem simpleWalkPastSigma_eq_comap {n : ℕ} (past : Ω → Fin n → ℝ) :
    simpleWalkPastSigma past =
      (inferInstance : MeasurableSpace (Fin n → ℝ)).comap past := by
  exact congrArg (fun m : MeasurableSpace (Fin n → ℝ) => m.comap past)
    (show borel (Fin n → ℝ) = (inferInstance : MeasurableSpace (Fin n → ℝ)) from
      BorelSpace.measurable_eq.symm)

def simpleWalkIncrementFiltration (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) :
    Filtration ℕ mΩ where
  seq n := simpleWalkPastSigma (simpleWalkIncrementHistory Z n)
  mono' := by
    intro i j hij
    let : MeasurableSpace Ω := simpleWalkPastSigma (simpleWalkIncrementHistory Z j)
    have hm : Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory Z j)]
        (simpleWalkIncrementHistory Z j) := by
      rw [simpleWalkPastSigma_eq_comap]
      exact comap_measurable _
    change simpleWalkPastSigma (simpleWalkIncrementHistory Z i) ≤ _
    rw [simpleWalkPastSigma_eq_comap]
    apply Measurable.comap_le
    apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply (⟨k.val, lt_of_lt_of_le k.isLt hij⟩ : Fin j)).comp hm
  le' n := simpleWalkPastSigma_le _ (measurable_pi_iff.mpr (fun i : Fin n => hZ i.val))

/-- The next history sigma-algebra is exactly past together with last. -/
theorem simpleWalkIncrementFiltration_succ
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) (n : ℕ) :
    simpleWalkIncrementFiltration Z hZ (n + 1) =
      (inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (simpleWalkIncrementHistory Z n ω, Z n ω)) := by
  change simpleWalkPastSigma (simpleWalkIncrementHistory Z (n + 1)) = _
  rw [simpleWalkPastSigma_eq_comap]
  apply le_antisymm
  · let : MeasurableSpace Ω :=
      (inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (simpleWalkIncrementHistory Z n ω, Z n ω))
    have hm : Measurable[(inferInstance : MeasurableSpace ((Fin n → ℝ) × ℝ)).comap
        (fun ω => (simpleWalkIncrementHistory Z n ω, Z n ω))]
        (fun ω => (simpleWalkIncrementHistory Z n ω, Z n ω)) := comap_measurable _
    apply Measurable.comap_le
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.lastCases with
    | last => exact measurable_snd.comp hm
    | cast i => exact (measurable_pi_apply i).comp (measurable_fst.comp hm)
  · let : MeasurableSpace Ω :=
      (inferInstance : MeasurableSpace (Fin (n + 1) → ℝ)).comap
        (simpleWalkIncrementHistory Z (n + 1))
    have hm : Measurable (simpleWalkIncrementHistory Z (n + 1)) := comap_measurable _
    apply Measurable.comap_le
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.castSucc).comp hm)
    · exact (measurable_pi_apply (Fin.last n)).comp hm

/-- The actual last increment is independent of its actual finite past. -/
theorem simpleWalkIncrement_independent_past
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hind : iIndepFun Z μ) (n : ℕ) :
    Indep (MeasurableSpace.comap (Z n) (borel ℝ))
      (simpleWalkPastSigma (simpleWalkIncrementHistory Z n)) μ := by
  classical
  have hd : Disjoint ({n} : Finset ℕ) (Finset.range n) := by simp
  have h := hind.indepFun_finset {n} (Finset.range n) hd hZ
  have hcomp := h.comp
    (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
    (measurable_pi_iff.mpr (fun i : Fin n =>
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range n)))
  change IndepFun (Z n) (simpleWalkIncrementHistory Z n) μ at hcomp
  rw [simpleWalkPastSigma_eq_comap]
  have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
  rw [hb]
  exact (IndepFun_iff_Indep _ _ _).mp hcomp

end ProSto.Martingales
