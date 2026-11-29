import ProSto.Gaussian.DarmoisSkitovichCommonSupport

/-! The exact finite partition of the nonzero coefficient-product support by
actual ratios a_i/b_i. Repeated ratios are grouped, and zero coefficients
are excluded only where the literal source makes no Gaussian conclusion. -/
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichRatioSet {ι : Type*} [Fintype ι] (a b : ι → ℝ) : Finset ℝ := by
  classical
  exact (darmoisSkitovichCommonSupport a b).image (fun i => a i/b i)

abbrev DarmoisSkitovichRatioIndex {ι : Type*} [Fintype ι] (a b : ι → ℝ) :=
  ↥(darmoisSkitovichRatioSet a b)

def darmoisSkitovichRatioFiber {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (r : ℝ) : Finset ι := by
  classical
  exact (darmoisSkitovichCommonSupport a b).filter (fun i => a i/b i=r)

theorem darmoisSkitovich_common_support_mem {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (i : ι) :
    i ∈ darmoisSkitovichCommonSupport a b ↔ a i*b i ≠ 0 := by
  classical
  simp [darmoisSkitovichCommonSupport]

theorem darmoisSkitovich_ratio_mem {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (i : ι) (hi : i ∈ darmoisSkitovichCommonSupport a b) :
    a i/b i ∈ darmoisSkitovichRatioSet a b := by
  classical
  exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem darmoisSkitovich_ratio_ne_zero {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (r : DarmoisSkitovichRatioIndex a b) : (r:ℝ) ≠ 0 := by
  classical
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp r.prop
  have hc := (darmoisSkitovich_common_support_mem a b i).mp hi
  rw [← he]
  exact div_ne_zero (mul_ne_zero_iff.mp hc).1 (mul_ne_zero_iff.mp hc).2

theorem darmoisSkitovich_fiber_coefficient {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (r : ℝ) (i : ι) (hi : i ∈ darmoisSkitovichRatioFiber a b r) :
    a i = r*b i ∧ a i ≠ 0 ∧ b i ≠ 0 := by
  classical
  obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hi
  have hc := (darmoisSkitovich_common_support_mem a b i).mp hs
  have hb := (mul_ne_zero_iff.mp hc).2
  exact ⟨(div_eq_iff hb).mp hr,(mul_ne_zero_iff.mp hc).1,hb⟩

theorem darmoisSkitovich_sum_fibers {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ) :
    (∑ r ∈ darmoisSkitovichRatioSet a b,
      ∑ i ∈ darmoisSkitovichRatioFiber a b r, f i) =
      ∑ i ∈ darmoisSkitovichCommonSupport a b, f i := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun i hi => darmoisSkitovich_ratio_mem a b i hi) f

def darmoisSkitovichGroupProfile {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ → ℝ) (r u : ℝ) : ℝ :=
  ∑ i ∈ darmoisSkitovichRatioFiber a b r, f i (b i*u)

theorem darmoisSkitovich_group_profile_sum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ → ℝ) (s t : ℝ) :
    (∑ r : DarmoisSkitovichRatioIndex a b,
      darmoisSkitovichGroupProfile a b f r ((r:ℝ)*s+t)) =
      ∑ i ∈ darmoisSkitovichCommonSupport a b, f i (a i*s+b i*t) := by
  classical
  rw [Finset.sum_coe_sort (darmoisSkitovichRatioSet a b)
    (fun r : ℝ => darmoisSkitovichGroupProfile a b f r (r*s+t))]
  have he : (∑ r ∈ darmoisSkitovichRatioSet a b,
      darmoisSkitovichGroupProfile a b f r (r*s+t)) =
      ∑ r ∈ darmoisSkitovichRatioSet a b,
        ∑ i ∈ darmoisSkitovichRatioFiber a b r, f i (a i*s+b i*t) := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [(darmoisSkitovich_fiber_coefficient a b r i hi).1]
    ring
  rw [he,darmoisSkitovich_sum_fibers]

end ProSto.Gaussian
