import ProSto.Basics.StableLevyJ1TimeErrorCalculus
import ProSto.Basics.StableLevyJ1KnotTimeChange
import Mathlib.Algebra.BigOperators.Fin

/-! Genuine increasing clock maps align every finite strictly ordered
interior jump grid. An explicit deterministic error bound is derived
by adding supported knot moves; no favorable-clock contract is assumed. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_finite_knots_alignment (k : ℕ) (u v : Fin k → StableLevyJ1Time)
    (hu : StrictMono u) (hv : StrictMono v)
    (hue : ∀ i, 0 < u i ∧ u i < 1) (hve : ∀ i, 0 < v i ∧ v i < 1) :
    ∃ σ : StableLevyJ1TimeChange, (∀ i, σ (u i) = v i) ∧
      stableLevyJ1TimeError σ ≤ (3 : ℝ≥0∞)^k * ∑ i, edist (u i) (v i) := by
  induction k with
  | zero =>
    refine ⟨OrderIso.refl _,fun i => Fin.elim0 i,?_⟩
    rw [stableLevyJ1TimeError_refl]
    exact bot_le
  | succ k ih =>
    cases k with
    | zero =>
      let σ := stableLevyJ1KnotTimeChange (u 0) (v 0) (hue 0).1 (hue 0).2 (hve 0).1 (hve 0).2
      refine ⟨σ,?_,?_⟩
      · intro i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        exact Subtype.ext (stableLevyJ1KnotTimeChange_apply _ _ _ _ _ _)
      · calc
          stableLevyJ1TimeError σ ≤ edist (v 0) (u 0) := by
            simpa only [edist_dist,Subtype.dist_eq,Real.dist_eq] using stableLevyJ1KnotTimeChange_time_error
              (u 0) (v 0) (hue 0).1 (hue 0).2 (hve 0).1 (hve 0).2
          _ = ∑ i : Fin 1, edist (u i) (v i) := by simp [edist_comm]
          _ ≤ (3 : ℝ≥0∞)^1 * ∑ i : Fin 1, edist (u i) (v i) := by
            have hκ : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞)^1 := by norm_num
            simpa only [MulOneClass.one_mul] using mul_le_mul_of_nonneg_right hκ (show (0 : ℝ≥0∞) ≤ (∑ i : Fin 1, edist (u i) (v i)) from bot_le)
    | succ m =>
      obtain ⟨σ,hσ,hσerr⟩ := ih (fun j : Fin (m+1) => u j.castSucc) (fun j => v j.castSucc)
        (fun i j hij => hu hij) (fun i j hij => hv hij) (fun j => hue j.castSucc) (fun j => hve j.castSucc)
      let a := v (Fin.last m).castSucc
      let r := σ (u (Fin.last (m+1)))
      let s := v (Fin.last (m+1))
      have har : a < r := by
        dsimp only [a,r]
        rw [← hσ (Fin.last m)]
        exact σ.strictMono (hu (Fin.castSucc_lt_last _))
      have has : a < s := hv (Fin.castSucc_lt_last _)
      have hr1 : r < 1 := by
        have hσ1 : σ (1 : StableLevyJ1Time) = 1 := by change σ ⊤ = ⊤;exact σ.map_top
        simpa only [hσ1] using σ.strictMono (hue (Fin.last (m+1))).2
      have hs1 : s < 1 := (hve _).2
      let τ := stableLevyJ1SupportedKnotTimeChange a r s a.property.1 har has hr1 hs1
      have hτr : τ r = s := Subtype.ext (stableLevyJ1SupportedKnotTimeChange_apply a r s a.property.1 har has hr1 hs1)
      let D : ℝ≥0∞ := ∑ i : Fin (m+2), edist (u i) (v i)
      have hDold : (∑ i : Fin (m+1), edist (u i.castSucc) (v i.castSucc)) ≤ D := by
        dsimp only [D]
        rw [Fin.sum_univ_castSucc (fun i : Fin (m+2) => edist (u i) (v i))]
        exact le_add_of_nonneg_right bot_le
      have hE : stableLevyJ1TimeError σ ≤ (3 : ℝ≥0∞)^(m+1)*D := by
        apply hσerr.trans
        gcongr
      have hlast : edist s (u (Fin.last (m+1))) ≤ D := by
        simpa only [s,D,edist_comm] using Finset.single_le_sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (m+2)))) => (bot_le : (0 : ℝ≥0∞) ≤ edist (u i) (v i)))
          (Finset.mem_univ (Fin.last (m+1)))
      have hτerr : stableLevyJ1TimeError τ ≤ D+stableLevyJ1TimeError σ :=
        (stableLevyJ1TimeError_supported_bound a r s har has hr1 hs1).trans
          ((stableLevyJ1TimeError_value_bound σ s (u (Fin.last (m+1)))).trans (add_le_add hlast le_rfl))
      have hDκ : D ≤ (3 : ℝ≥0∞)^(m+1)*D := by
        have hκ : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞)^(m+1) := one_le_pow₀ (by norm_num)
        simpa only [MulOneClass.one_mul] using mul_le_mul_of_nonneg_right hκ (show (0 : ℝ≥0∞) ≤ D from bot_le)
      refine ⟨σ.trans τ,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hτr
        · change τ (σ (u j.castSucc)) = v j.castSucc
          rw [hσ j]
          apply stableLevyJ1SupportedKnotTimeChange_fix
          exact hv.monotone (show j.castSucc ≤ (Fin.last m).castSucc from Fin.le_last j)
      · calc
          stableLevyJ1TimeError (σ.trans τ) ≤ stableLevyJ1TimeError τ+stableLevyJ1TimeError σ :=
            stableLevyJ1TimeError_comp σ τ
          _ ≤ (D+stableLevyJ1TimeError σ)+stableLevyJ1TimeError σ := add_le_add hτerr le_rfl
          _ ≤ (D+(3 : ℝ≥0∞)^(m+1)*D)+(3 : ℝ≥0∞)^(m+1)*D := by gcongr
          _ ≤ ((3 : ℝ≥0∞)^(m+1)*D+(3 : ℝ≥0∞)^(m+1)*D)+(3 : ℝ≥0∞)^(m+1)*D :=
            add_le_add (add_le_add hDκ le_rfl) le_rfl
          _ = (3 : ℝ≥0∞)^(m+2)*D := by rw [pow_succ];ring

end ProSto.Basics
