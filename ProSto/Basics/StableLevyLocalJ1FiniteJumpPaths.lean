import ProSto.Basics.StableLevyLocalJ1RestrictionConvergence
import ProSto.Basics.StableLevyJ1ConstantAddition
import ProSto.Basics.StableLevyJ1RealFiniteJumpPaths

/-! Actual half-line finite marked-jump paths with an initial constant.
Their finite-horizon restrictions are the actual real-time J1 jump paths,
including an arrival exactly at the terminal observation time. -/
open Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1CutJump (r t : ℝ≥0) : ℝ := if t < r then 0 else 1

theorem stableLevyLocalJ1CutJump_isCadlag (r : ℝ≥0) : IsCadlag (stableLevyLocalJ1CutJump r) := by
  constructor
  · intro t
    by_cases ht : t < r
    · apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      change s < r at hs
      simp only [stableLevyLocalJ1CutJump,ite_eq_left ht,ite_eq_left hs]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsr : ¬s < r := not_lt.mpr ((not_lt.mp ht).trans hs.le)
      simp only [stableLevyLocalJ1CutJump,ite_eq_right ht,ite_eq_right hsr]
  · intro t
    by_cases ht : t ≤ r
    · refine ⟨0,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [stableLevyLocalJ1CutJump,ite_eq_left (hs.trans_le ht)]
    · refine ⟨1,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
      change r < s at hs
      simp only [stableLevyLocalJ1CutJump,ite_eq_right (not_lt.mpr hs.le)]

theorem stableLevyLocalJ1_finite_sum_isCadlag {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → ℝ≥0) (z : ι → ℝ) :
    IsCadlag (fun t => c+∑ i,z i*stableLevyLocalJ1CutJump (r i) t) := by
  classical
  have hsum (s : Finset ι) : IsCadlag (fun t => ∑ i ∈ s,z i*stableLevyLocalJ1CutJump (r i) t) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi,Pi.smul_apply,smul_eq_mul] using
        ((stableLevyLocalJ1CutJump_isCadlag (r i)).const_smul (z i)).continuous_comp₂ ih continuous_add
  exact (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 => c)).continuous_comp₂ (hsum Finset.univ) continuous_add

def stableLevyLocalJ1FiniteJumpPath {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → ℝ≥0) (z : ι → ℝ) : StableLevyLocalJ1Path :=
  ⟨fun t => c+∑ i,z i*stableLevyLocalJ1CutJump (r i) t,stableLevyLocalJ1_finite_sum_isCadlag c r z⟩

theorem stableLevyLocalJ1FiniteJumpPath_restriction {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → ℝ≥0) (z : ι → ℝ) (T : ℝ≥0) (hT : 0 < T) :
    stableLevyLocalJ1Restriction (stableLevyLocalJ1FiniteJumpPath c r z) T =
      stableLevyJ1AddConstant c (stableLevyJ1RealFiniteJumpPath (fun i => (r i : ℝ)/(T : ℝ)) z) := by
  classical
  apply StableLevyJ1Path.ext
  funext t
  change c+(∑ i,z i*stableLevyLocalJ1CutJump (r i) (stableLevyJ1ScaledTime T t)) =
    c+(stableLevyJ1RealFiniteJumpPath _ _).val t
  rw [stableLevyJ1RealFiniteJumpPath_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have he : (r i : ℝ)/(T : ℝ) ≤ (t : ℝ) ↔ r i ≤ stableLevyJ1ScaledTime T t := by
    rw [div_le_iff₀ (show (0 : ℝ) < T from hT)]
    change (r i : ℝ) ≤ (t : ℝ)*(T : ℝ) ↔ (r i : ℝ) ≤ (T : ℝ)*(t : ℝ)
    rw [mul_comm]
  simp only [he]
  by_cases ht : stableLevyJ1ScaledTime T t < r i
  · simp [stableLevyLocalJ1CutJump,ht,not_le.mpr ht]
  · simp [stableLevyLocalJ1CutJump,ht,le_of_not_gt ht]

end ProSto.Basics
