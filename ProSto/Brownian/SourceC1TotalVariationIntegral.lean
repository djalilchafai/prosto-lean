import ProSto.Brownian.BmvarUniformPartitions
import ProSto.Brownian.BmvarSourceQuadraticLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! Total variation of a continuously differentiable function on its actual
interval, and the archived formula's different fixed integration endpoints. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace ProSto.Brownian

theorem c1_partition_variation_integral {u v : ℝ} (huv : u < v) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc u v)) :
    let V := fun δ : IntervalPartition u v => ∑ i ∈ Finset.range δ.numSteps,
      |f (δ.point (i+1))-f (δ.point i)|
    let I := ∫ x in u..v, |derivWithin f (Icc u v) x|
    IsLUB (range V) I := by
  let g := derivWithin f (Icc u v)
  let V := fun δ : IntervalPartition u v => ∑ i ∈ Finset.range δ.numSteps,
    |f (δ.point (i+1))-f (δ.point i)|
  let I := ∫ x in u..v, |g x|
  have hgc : ContinuousOn g (Icc u v) := hf.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl
  have hsub {a b : ℝ} (ha : u ≤ a) (hb : b ≤ v) : Icc a b ⊆ Icc u v := Icc_subset_Icc ha hb
  have hgint {a b : ℝ} (ha : u ≤ a) (hb : b ≤ v) (hab : a ≤ b) :
      IntervalIntegrable (fun x => |g x|) volume a b :=
    (hgc.abs.mono (by rw [uIcc_of_le hab]; exact hsub ha hb)).intervalIntegrable
  have hd {a b x : ℝ} (ha : u ≤ a) (hb : b ≤ v) (hx : x ∈ Ioo a b) : HasDerivAt f (g x) x := by
    apply ((hf.differentiableOn one_ne_zero x ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩).hasDerivWithinAt).hasDerivAt
    exact Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb)
  have hsum (δ : IntervalPartition u v) : (∑ i ∈ Finset.range δ.numSteps,
      ∫ x in δ.point i..δ.point (i+1), |g x|) = I := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · rw [δ.point_zero,δ.point_last]
    · intro i hi
      exact hgint (δ.point_in_interval i hi.le).1 (δ.point_in_interval (i+1) hi).2 (δ.strict_mono i hi).le
  constructor
  · rintro _ ⟨δ,rfl⟩
    change V δ ≤ I
    rw [← hsum δ]
    apply Finset.sum_le_sum
    intro i hi
    have hn := Finset.mem_range.mp hi
    have ha := (δ.point_in_interval i hn.le).1
    have hb := (δ.point_in_interval (i+1) hn).2
    have hab := (δ.strict_mono i hn).le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.continuousOn.mono (hsub ha hb)) (fun x hx => hd ha hb hx)
      ((hgc.mono (by rw [uIcc_of_le hab]; exact hsub ha hb)).intervalIntegrable)
    rw [← hFTC]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  · intro C hC
    change I ≤ C
    by_contra! h
    let ε := (I-C)/(2*(v-u))
    have he : 0 < ε := div_pos (sub_pos.mpr h) (mul_pos (by norm_num) (sub_pos.mpr huv))
    obtain ⟨η,hη,hclose⟩ := (Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hgc.abs)) ε he
    obtain ⟨n,hn⟩ := ((bmvarUniformPartition_mesh_tendsto u v huv).eventually (gt_mem_nhds hη)).exists
    let δ := bmvarUniformPartition u v huv n
    have hsmall : intervalPartitionMesh δ < η := hn
    have hest (i : ℕ) (hi : i ∈ Finset.range δ.numSteps) :
        (∫ x in δ.point i..δ.point (i+1), |g x|) ≤ |f (δ.point (i+1))-f (δ.point i)| +
          ε*(δ.point (i+1)-δ.point i) := by
      let a := δ.point i
      let b := δ.point (i+1)
      have hn := Finset.mem_range.mp hi
      have ha : u ≤ a := (δ.point_in_interval i hn.le).1
      have hb : b ≤ v := (δ.point_in_interval (i+1) hn).2
      have hab : a < b := δ.strict_mono i hn
      obtain ⟨z,hz,hM⟩ := exists_hasDerivAt_eq_slope f g hab
        (hf.continuousOn.mono (hsub ha hb)) (fun x hx => hd ha hb hx)
      have hz' := (eq_div_iff (sub_pos.mpr hab).ne').mp hM
      have hzabs : |f b - f a| = |g z| * (b-a) := by
        rw [← hz',abs_mul,abs_of_pos (sub_pos.mpr hab)]
      change (∫ x in a..b, |g x|) ≤ |f b-f a| + ε*(b-a)
      calc
        _ ≤ ∫ _ in a..b, (|g z|+ε) := by
          apply intervalIntegral.integral_mono_on hab.le (hgint ha hb hab.le) intervalIntegrable_const
          intro x hx
          have hdist : dist x z < η := by
            rw [Real.dist_eq,abs_lt]
            have hs := ((δ.step_le_mesh i hn).trans_lt hsmall)
            change b-a < η at hs
            have ⟨h1,h2⟩ := hx
            have ⟨h3,h4⟩ := hz
            constructor <;> linarith
          have hh := hclose x (hsub ha hb hx) z (hsub ha hb ⟨hz.1.le,hz.2.le⟩) hdist
          rw [Real.dist_eq,abs_lt] at hh
          linarith [hh.2]
        _ = _ := by rw [intervalIntegral.integral_const,hzabs]; simp only [smul_eq_mul]; ring
    have hes := Finset.sum_le_sum hest
    rw [hsum δ,Finset.sum_add_distrib,← Finset.mul_sum,δ.step_sum] at hes
    have hV : V δ ≤ C := hC ⟨δ,rfl⟩
    change I ≤ V δ + ε*(v-u) at hes
    have heq : ε*(v-u) = (I-C)/2 := by dsimp [ε]; field_simp [sub_ne_zero.mpr huv.ne']
    linarith [heq]

theorem c1_archived_fixed_unit_endpoints :
    let V := fun δ : IntervalPartition 0 2 => ∑ i ∈ Finset.range δ.numSteps,
      |id (δ.point (i+1))-id (δ.point i)|
    sSup (range V) = 2 ∧ (∫ x in (0:ℝ)..1, |deriv id x|) = 1 ∧
      sSup (range V) ≠ (∫ x in (0:ℝ)..1, |deriv id x|) := by
  let V := fun δ : IntervalPartition 0 2 => ∑ i ∈ Finset.range δ.numSteps,
    |id (δ.point (i+1))-id (δ.point i)|
  have h (δ : IntervalPartition 0 2) : V δ = 2 := by
    dsimp [V]
    calc
      _ = ∑ i ∈ Finset.range δ.numSteps, (δ.point (i+1)-δ.point i) :=
        Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (δ.point_monotone (Nat.le_succ i)))
      _ = 2 := by simpa using δ.step_sum
  have hr : range V = {2} := by
    ext x
    constructor
    · rintro ⟨δ,rfl⟩; exact h δ
    · rintro rfl; exact ⟨bmvarUniformPartition 0 2 (by norm_num) 0,h _⟩
  have hi : (∫ x in (0:ℝ)..1, |deriv id x|) = 1 := by simp
  change sSup (range V) = 2 ∧ _ ∧ sSup (range V) ≠ _
  rw [hr,csSup_singleton,hi]; norm_num

end ProSto.Brownian
