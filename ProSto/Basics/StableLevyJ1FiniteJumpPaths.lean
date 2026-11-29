import ProSto.Basics.StableLevyJ1SingleJumpMapping
import ProSto.Basics.StableLevyJ1FiniteKnotAlignment

/-! Actual finite marked-jump paths and their J1 time-alignment bound.
The total path definition allows repetitions, endpoints and zero marks.
The continuity estimate explicitly uses strictly ordered interior knots. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_finite_jump_sum_cadlag {ι : Type*} [Fintype ι]
    (u : ι → StableLevyJ1Time) (z : ι → ℝ) :
    IsCadlag (fun t => ∑ i, z i*stableLevyJ1CutJump (u i) t) := by
  classical
  have hsum (s : Finset ι) : IsCadlag (fun t => ∑ i ∈ s, z i*stableLevyJ1CutJump (u i) t) := by
    induction s using Finset.induction_on with
    | empty =>
      change IsCadlag (fun _ : StableLevyJ1Time => (0 : ℝ))
      exact IsCadlag.const
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi,stableLevyJ1SingleJump] using
        ((stableLevyJ1SingleJump (u i) (z i)).cadlag.continuous_comp₂ ih continuous_add)
  exact hsum Finset.univ

def stableLevyJ1FiniteJumpPath {ι : Type*} [Fintype ι]
    (u : ι → StableLevyJ1Time) (z : ι → ℝ) : StableLevyJ1Path :=
  ⟨fun t => ∑ i, z i*stableLevyJ1CutJump (u i) t,stableLevyJ1_finite_jump_sum_cadlag u z⟩

theorem stableLevyJ1FiniteJumpPath_space_error {ι : Type*} [Fintype ι]
    (u v : ι → StableLevyJ1Time) (z w : ι → ℝ) (σ : StableLevyJ1TimeChange)
    (hσ : ∀ i, σ (u i) = v i) :
    stableLevyJ1SpaceError (stableLevyJ1FiniteJumpPath v w).val (stableLevyJ1FiniteJumpPath u z).val σ ≤
      ∑ i, edist (w i) (z i) := by
  apply iSup_le
  intro t
  have hcut (i : ι) : stableLevyJ1CutJump (v i) (σ t) = stableLevyJ1CutJump (u i) t := by
    rw [← hσ i]
    simp only [stableLevyJ1CutJump,OrderIso.lt_iff_lt]
  change edist (∑ i, w i*stableLevyJ1CutJump (v i) (σ t)) (∑ i, z i*stableLevyJ1CutJump (u i) t) ≤ _
  simp_rw [hcut]
  rw [edist_eq_enorm_sub,← Finset.sum_sub_distrib]
  apply (enorm_sum_le Finset.univ _).trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases ht : t < u i
  · simp only [stableLevyJ1CutJump,ite_eq_left ht,MulZeroClass.mul_zero,sub_self,enorm_zero]
    exact bot_le
  · simp only [stableLevyJ1CutJump,ite_eq_right ht,MulOneClass.mul_one]
    rw [edist_eq_enorm_sub]

theorem stableLevyJ1FiniteJumpPath_edist_bound (k : ℕ)
    (u v : Fin k → StableLevyJ1Time) (z w : Fin k → ℝ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hue : ∀ i, 0 < u i ∧ u i < 1) (hve : ∀ i, 0 < v i ∧ v i < 1) :
    edist (stableLevyJ1FiniteJumpPath v w) (stableLevyJ1FiniteJumpPath u z) ≤
      max ((3 : ℝ≥0∞)^k * ∑ i, edist (u i) (v i)) (∑ i, edist (w i) (z i)) := by
  obtain ⟨σ,hσ,hclock⟩ := stableLevyJ1_finite_knots_alignment k u v hu hv hue hve
  exact (stableLevyJ1EDist_le_cost _ _ σ).trans
    (max_le_max hclock (stableLevyJ1FiniteJumpPath_space_error u v z w σ hσ))

end ProSto.Basics
