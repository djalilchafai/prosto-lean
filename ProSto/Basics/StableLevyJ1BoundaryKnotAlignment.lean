import ProSto.Basics.StableLevyJ1FiniteJumpPaths
import Mathlib.Data.Finset.Sort

/-! Actual finite jump alignment also permits a terminal jump at one,
provided the approximating terminal knot is fixed at one. This preserves
the J1 endpoint convention instead of moving a terminal jump inward. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1FiniteJumpPath_boundary_edist_bound (k : ℕ)
    (u v : Fin k → StableLevyJ1Time) (z w : Fin k → ℝ)
    (hu : StrictMono u) (hv : StrictMono v) (hup : ∀ i,0 < u i) (hvp : ∀ i,0 < v i)
    (hend : ∀ i,u i = 1 ↔ v i = 1) :
    let A := Finset.univ.filter (fun i : Fin k => u i < 1)
    let O := A.orderIsoOfFin rfl
    edist (stableLevyJ1FiniteJumpPath v w) (stableLevyJ1FiniteJumpPath u z) ≤
      max ((3 : ℝ≥0∞)^A.card*∑ j : Fin A.card,edist (u (O j).val) (v (O j).val)) (∑ i,edist (w i) (z i)) := by
  classical
  dsimp only
  let A := Finset.univ.filter (fun i : Fin k => u i < 1)
  let O := A.orderIsoOfFin rfl
  let U : Fin A.card → StableLevyJ1Time := fun j => u (O j).val
  let V : Fin A.card → StableLevyJ1Time := fun j => v (O j).val
  have hU : StrictMono U := fun i j hij => hu (O.strictMono hij)
  have hV : StrictMono V := fun i j hij => hv (O.strictMono hij)
  have hUi (j : Fin A.card) : 0 < U j ∧ U j < 1 := ⟨hup _,(Finset.mem_filter.mp (O j).property).2⟩
  have hVi (j : Fin A.card) : 0 < V j ∧ V j < 1 := by
    refine ⟨hvp _,?_⟩
    apply lt_of_le_of_ne (show V j ≤ 1 from (V j).property.2)
    intro he
    have hu1 := (hend (O j).val).mpr he
    exact (not_lt.mpr (le_of_eq hu1.symm)) (hUi j).2
  obtain ⟨σ,hσ,hclock⟩ := stableLevyJ1_finite_knots_alignment A.card U V hU hV hUi hVi
  have hfull (i : Fin k) : σ (u i) = v i := by
    by_cases hi : u i < 1
    · have hAi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      have hh := hσ (O.symm ⟨i,hAi⟩)
      simpa only [U,V,OrderIso.apply_symm_apply] using hh
    · have hu1 : u i = 1 := le_antisymm (u i).property.2 (not_lt.mp hi)
      have hv1 := (hend i).mp hu1
      rw [hu1,hv1]
      exact σ.map_top
  exact (stableLevyJ1EDist_le_cost _ _ σ).trans
    (max_le_max hclock (stableLevyJ1FiniteJumpPath_space_error u v z w σ hfull))

end ProSto.Basics
