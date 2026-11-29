import ProSto.Basics.StableLevyJ1GridClocks
import ProSto.Basics.StableLevyFiniteStepCadlag

/-! Actual cadlag paths obtained by sampling an arbitrary real function
on a fixed finite rational grid. The floor convention at time one is
retained exactly. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyJ1GridCutSet (n : ℕ) : Finset StableLevyJ1Time :=
  Finset.univ.image (stableLevyJ1UniformGridPoint n)

theorem stableLevyJ1GridCutSet_zero (n : ℕ) : (0 : StableLevyJ1Time) ∈ stableLevyJ1GridCutSet n :=
  Finset.mem_image.mpr ⟨0,Finset.mem_univ _,stableLevyJ1UniformGridPoint_zero n⟩

theorem stableLevyJ1GridFloor_greatest (n : ℕ) (t c : StableLevyJ1Time)
    (hc : c ∈ stableLevyJ1GridCutSet n) (hct : c ≤ t) : c ≤ stableLevyJ1GridFloor n t := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  have hjt : (j.val : ℝ) ≤ M*(t : ℝ) := by
    have ht : (j.val : ℝ)/M ≤ (t : ℝ) := hct
    nlinarith [(div_le_iff₀ hM).mp ht]
  have hfl : j.val ≤ Nat.floor (M*(t : ℝ)) := (Nat.le_floor_iff (mul_nonneg hM.le t.property.1)).mpr hjt
  change (j.val : ℝ)/M ≤ (Nat.floor (M*(t : ℝ)) : ℝ)/M
  exact div_le_div_of_nonneg_right (by exact_mod_cast hfl) hM.le

theorem stableLevyJ1GridFloor_eq_finite_floor (n : ℕ) (t : StableLevyJ1Time) :
    stableLevyJ1GridFloor n t = stableLevyFiniteCutFloor (stableLevyJ1GridCutSet n) (stableLevyJ1GridCutSet_zero n) t := by
  apply le_antisymm
  · apply stableLevyFiniteCutFloor_greatest
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · exact (stableLevyJ1GridFloor_bounds n t).1
  · have hh := stableLevyFiniteCutFloor_mem (stableLevyJ1GridCutSet n) (stableLevyJ1GridCutSet_zero n) t
    exact stableLevyJ1GridFloor_greatest n t _ hh.1 hh.2

theorem stableLevyJ1GridStep_isCadlag (n : ℕ) (f : StableLevyJ1Time → ℝ) :
    IsCadlag (fun t => f (stableLevyJ1GridFloor n t)) := by
  have he : (fun t => f (stableLevyJ1GridFloor n t)) =
      (fun t => f (stableLevyFiniteCutFloor (stableLevyJ1GridCutSet n) (stableLevyJ1GridCutSet_zero n) t)) := by
    funext t
    rw [stableLevyJ1GridFloor_eq_finite_floor]
  rw [he]
  exact stableLevyFiniteStep_isCadlag _ _ f

def stableLevyJ1GridStepPath (n : ℕ) (f : StableLevyJ1Time → ℝ) : StableLevyJ1Path :=
  ⟨fun t => f (stableLevyJ1GridFloor n t),stableLevyJ1GridStep_isCadlag n f⟩

theorem stableLevyJ1_edist_le_of_uniform_bound (x y : StableLevyJ1Path) (ε : ℝ)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) : edist x y ≤ ENNReal.ofReal ε := by
  apply (stableLevyJ1EDist_le_cost x.val y.val (OrderIso.refl _)).trans
  apply max_le
  · simp only [stableLevyJ1TimeError,OrderIso.refl_apply,edist_self,iSup_const]
    exact bot_le
  · apply iSup_le
    intro t
    rw [OrderIso.refl_apply,edist_dist]
    exact ENNReal.ofReal_le_ofReal (hb t)

theorem stableLevyJ1GridStep_edist_le_of_uniform_bound (n : ℕ) (f g : StableLevyJ1Time → ℝ) (ε : ℝ)
    (hb : ∀ t,dist (f t) (g t) ≤ ε) : edist (stableLevyJ1GridStepPath n f) (stableLevyJ1GridStepPath n g) ≤ ENNReal.ofReal ε :=
  stableLevyJ1_edist_le_of_uniform_bound _ _ ε (fun t => hb (stableLevyJ1GridFloor n t))

end ProSto.Basics
