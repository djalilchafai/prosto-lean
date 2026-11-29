import ProSto.Basics.StableLevyJ1SupportedFiniteJumpPaths
import ProSto.Basics.StableLevyJ1LinearDriftContinuity

/-! Exact marked-clock alignment on the active finite jump set. Identical
marks cause zero raw space error even when their sizes are unbounded.
Only the number and time displacements of active jumps enter the bound;
a common linear compensation is controlled through the same clock. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_supported_clock_comparison (k : ℕ) (u v z : Fin k → ℝ)
    (A : Finset (Fin k)) (hz : ∀ i,i ∉ A → z i = 0) (hu : StrictMono u) (hv : StrictMono v)
    (hui : ∀ i,i ∈ A → 0 < u i ∧ u i < 1) (hvi : ∀ i,i ∈ A → 0 < v i ∧ v i < 1) (c : ℝ) :
    let B := (3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,
      edist (stableLevyJ1ClippedTime (u (A.orderIsoOfFin rfl j).val))
        (stableLevyJ1ClippedTime (v (A.orderIsoOfFin rfl j).val))
    edist (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath v z))
      (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath u z)) ≤ B+ENNReal.ofReal |c| *B := by
  classical
  let O := A.orderIsoOfFin rfl
  let U := fun j : Fin A.card => stableLevyJ1ClippedTime (u (O j).val)
  let V := fun j : Fin A.card => stableLevyJ1ClippedTime (v (O j).val)
  let Z := fun j : Fin A.card => z (O j).val
  have hU (j : Fin A.card) : (U j).val = u (O j).val :=
    congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) ⟨(hui _ (O j).property).1.le,(hui _ (O j).property).2.le⟩)
  have hV (j : Fin A.card) : (V j).val = v (O j).val :=
    congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) ⟨(hvi _ (O j).property).1.le,(hvi _ (O j).property).2.le⟩)
  have hUm : StrictMono U := by
    intro i j hij
    change (U i).val < (U j).val
    rw [hU,hU]
    exact hu (O.strictMono hij)
  have hVm : StrictMono V := by
    intro i j hij
    change (V i).val < (V j).val
    rw [hV,hV]
    exact hv (O.strictMono hij)
  have hUi (j : Fin A.card) : 0 < U j ∧ U j < 1 := by
    change 0 < (U j).val ∧ (U j).val < 1
    rw [hU]
    exact hui _ (O j).property
  have hVi (j : Fin A.card) : 0 < V j ∧ V j < 1 := by
    change 0 < (V j).val ∧ (V j).val < 1
    rw [hV]
    exact hvi _ (O j).property
  obtain ⟨σ,hσ,hclock⟩ := stableLevyJ1_finite_knots_alignment A.card U V hUm hVm hUi hVi
  have hspace : stableLevyJ1SpaceError (stableLevyJ1FiniteJumpPath V Z).val (stableLevyJ1FiniteJumpPath U Z).val σ = 0 := by
    apply le_antisymm _ (show (0 : ℝ≥0∞) ≤ _ from bot_le)
    have hh := stableLevyJ1FiniteJumpPath_space_error U V Z Z σ hσ
    simpa only [edist_self,Finset.sum_const_zero] using hh
  rw [stableLevyJ1RealFiniteJumpPath_supported_interior k u z A hz hui,
    stableLevyJ1RealFiniteJumpPath_supported_interior k v z A hz hvi]
  let B := (3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,edist (U j) (V j)
  change edist (stableLevyJ1AddLinearDrift c (stableLevyJ1FiniteJumpPath V Z))
    (stableLevyJ1AddLinearDrift c (stableLevyJ1FiniteJumpPath U Z)) ≤ B+ENNReal.ofReal |c| *B
  apply (stableLevyJ1EDist_le_cost _ _ σ).trans
  apply max_le
  · exact hclock.trans (le_add_right le_rfl)
  · have hh := stableLevyJ1AddLinearDrift_space_error c c
      (stableLevyJ1FiniteJumpPath V Z) (stableLevyJ1FiniteJumpPath U Z) σ
    simp only [edist_self,zero_add,hspace,add_zero] at hh
    have hb : ENNReal.ofReal |c| *stableLevyJ1TimeError σ ≤ ENNReal.ofReal |c| *B := by gcongr
    exact (hh.trans hb).trans (le_add_left le_rfl)

end ProSto.Basics
