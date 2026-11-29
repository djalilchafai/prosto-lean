import ProSto.Basics.StableLevyCadlagFiniteCutModulus
import ProSto.Basics.StableLevyJ1FiniteLeftNets

/-! Actual finite-step uniform approximations of every compact cadlag
path. The cut set is constructed from its derived finite-cut modulus and
an actual finite rational left net. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

private theorem stableLevyFiniteCutFloor_nonempty (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (t : StableLevyJ1Time) :
    (K.filter (fun c => c ≤ t)).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,bot_le⟩⟩

def stableLevyFiniteCutFloor (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (t : StableLevyJ1Time) : StableLevyJ1Time :=
  (K.filter (fun c => c ≤ t)).max' (stableLevyFiniteCutFloor_nonempty K h0 t)

theorem stableLevyFiniteCutFloor_mem (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (t : StableLevyJ1Time) :
    stableLevyFiniteCutFloor K h0 t ∈ K ∧ stableLevyFiniteCutFloor K h0 t ≤ t := by
  exact Finset.mem_filter.mp (Finset.max'_mem _ _)

theorem stableLevyFiniteCutFloor_greatest (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t c : StableLevyJ1Time) (hc : c ∈ K) (hct : c ≤ t) : c ≤ stableLevyFiniteCutFloor K h0 t :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hc,hct⟩)

theorem stableLevyCadlag_finite_step_uniform_approximation (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Finset StableLevyJ1Time,∃ h0 : 0 ∈ K,1 ∈ K ∧
      ∀ t : StableLevyJ1Time,dist (f (stableLevyFiniteCutFloor K h0 t)) (f t) < ε := by
  classical
  obtain ⟨S,η,hη,hmod⟩ := stableLevyCadlag_finite_cut_modulus f hf ε hε
  obtain ⟨G,hG0,hG1,hG⟩ := stableLevyJ1_finite_left_net η hη
  let K := S ∪ G
  have h0 : (0 : StableLevyJ1Time) ∈ K := Finset.mem_union_right S hG0
  refine ⟨K,h0,Finset.mem_union_right S hG1,fun t => ?_⟩
  let q := stableLevyFiniteCutFloor K h0 t
  have hqt : q ≤ t := (stableLevyFiniteCutFloor_mem K h0 t).2
  obtain ⟨g,hg,hgt,hgd⟩ := hG t
  have hgq : g ≤ q := stableLevyFiniteCutFloor_greatest K h0 t g (Finset.mem_union_right S hg) hgt
  have hqd : dist q t < η := by
    have hreal : dist q t ≤ dist g t := by
      rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (q : ℝ) ≤ (t : ℝ) from hqt)),
        abs_of_nonpos (sub_nonpos.mpr (show (g : ℝ) ≤ (t : ℝ) from hgt))]
      exact neg_le_neg (sub_le_sub_right (show (g : ℝ) ≤ (q : ℝ) from hgq) _)
    exact hreal.trans_lt hgd
  apply hmod q t hqt hqd
  intro c hc hcross
  have hcq := stableLevyFiniteCutFloor_greatest K h0 t c (Finset.mem_union_left G hc) hcross.2
  exact (not_lt.mpr hcq) hcross.1

end ProSto.Basics
