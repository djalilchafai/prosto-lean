import ProSto.Brownian.QuadraticVariationFrenchGrowthDefinition

/-! Arbitrary strict source partitions: the French local growth premise gives
an actual centered second-moment bound C*mesh^a*(v-u), not a supplied QV bound. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Brownian

theorem qv_french_partition_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hi : HasIndepIncrements X P)
    (hs : ∀ s t : ℝ≥0, s ≤ t → IdentDistrib (fun ω => X t ω-X s ω)
      (fun ω => X (t-s) ω-X 0 ω) P P)
    (c : ℝ) (hMean : ∀ s t : ℝ≥0, s ≤ t → (∫ ω,X t ω-X s ω ∂P)=0)
    (hVar : ∀ s t : ℝ≥0, s ≤ t → Var[(fun ω => X t ω-X s ω);P]=c*((t:ℝ)-(s:ℝ)))
    (a C ε : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hg : ∀ h : ℝ≥0, 0 < h → (h:ℝ) ≤ ε →
      MemLp (fun ω => X h ω-X 0 ω) 4 P ∧
      (∫ ω,|X h ω-X 0 ω|^4 ∂P) ≤ C*(h:ℝ)^(1+a))
    {u v : ℝ} (hu : 0 ≤ u) (δ : IntervalPartition u v)
    (he : intervalPartitionMesh δ ≤ ε) :
    MemLp (fun ω => brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω-c*(v-u)) 2 P ∧
    (∫ ω,(brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω-c*(v-u))^2 ∂P) ≤
      C*(intervalPartitionMesh δ)^a*(v-u) := by
  classical
  let t : ℕ → ℝ≥0 := fun i => (δ.point i).toNNReal
  let Y : Fin δ.numSteps → Ω → ℝ := fun i ω => X (t (i.val+1)) ω-X (t i.val) ω
  let dt : Fin δ.numSteps → ℝ := fun i => δ.point (i.val+1)-δ.point i.val
  have ht (i : ℕ) : (t i : ℝ)=δ.point i := Real.coe_toNNReal _ (δ.point_nonneg hu i)
  have hmono : Monotone t := fun i j hij => Real.toNNReal_le_toNNReal (δ.point_monotone hij)
  have hpos (i : Fin δ.numSteps) : 0 < dt i := sub_pos.mpr (δ.strict_mono i i.isLt)
  have hlt (i : Fin δ.numSteps) : t i.val < t (i.val+1) := by
    exact_mod_cast (show (t i.val : ℝ) < (t (i.val+1) : ℝ) by rw [ht,ht];exact δ.strict_mono i i.isLt)
  have hstep (i : Fin δ.numSteps) : (t (i.val+1):ℝ)-(t i.val:ℝ)=dt i := by rw [ht,ht]
  have hdt (i : Fin δ.numSteps) : dt i ≤ intervalPartitionMesh δ := δ.step_le_mesh i i.isLt
  have hb (i : Fin δ.numSteps) : MemLp (Y i) 4 P ∧ (∫ ω,|Y i ω|^4 ∂P) ≤ C*(dt i)^(1+a) := by
    have hh := qv_fourth_growth_step_transfer P X hs a C ε hg (t i.val) (t (i.val+1))
      (hlt i) ((hstep i).symm ▸ (hdt i).trans he)
    simpa only [Y,hstep] using hh
  have hInd : iIndepFun Y P := hi δ.numSteps (fun i : Fin (δ.numSteps+1) => t i.val)
    (fun i j hij => hmono hij)
  have hSq (i : Fin δ.numSteps) : (∫ ω,|Y i ω|^2 ∂P)=c*dt i := by
    have hv := variance_eq_sub ((hb i).1.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4))
    have hm := hMean (t i.val) (t (i.val+1)) (hlt i).le
    have hV := hVar (t i.val) (t (i.val+1)) (hlt i).le
    change (∫ ω,Y i ω ∂P)=0 at hm
    change Var[Y i;P]=c*((t (i.val+1):ℝ)-(t i.val:ℝ)) at hV
    rw [hstep] at hV
    simp only [hm,Pi.pow_apply,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at hv
    rw [hV] at hv
    simpa only [sq_abs] using hv.symm
  have hsum : (∑ i : Fin δ.numSteps,dt i)=v-u := by
    exact (Fin.sum_univ_eq_sum_range (fun i => δ.point (i+1)-δ.point i) δ.numSteps).trans δ.step_sum
  have hmsum : (∑ i : Fin δ.numSteps,c*dt i)=c*(v-u) := by rw [← Finset.mul_sum,hsum]
  have hh := qv_fourthMoment_centered_error_bound P Y hInd (fun i => (hb i).1) (fun i => c*dt i) hSq
  have hQ (ω : Ω) : (∑ i : Fin δ.numSteps,|Y i ω|^2)=
      brownianPartitionQuadraticVariation (fun t => X t.toNNReal) δ ω := by
    exact Fin.sum_univ_eq_sum_range (fun i => |X (δ.point (i+1)).toNNReal ω-X (δ.point i).toNNReal ω|^2) δ.numSteps
  have hM : 0 ≤ intervalPartitionMesh δ := (hpos ⟨0,δ.numSteps_pos⟩).le.trans (hdt ⟨0,δ.numSteps_pos⟩)
  have hB : (∑ i : Fin δ.numSteps,∫ ω,|Y i ω|^4 ∂P) ≤ C*(intervalPartitionMesh δ)^a*(v-u) := by
    calc
      _ ≤ ∑ i : Fin δ.numSteps,C*(dt i)^(1+a) := Finset.sum_le_sum (fun i _ => (hb i).2)
      _ ≤ ∑ i : Fin δ.numSteps,(C*(intervalPartitionMesh δ)^a)*dt i := by
        apply Finset.sum_le_sum
        intro i _
        have hp : (dt i)^a ≤ (intervalPartitionMesh δ)^a := Real.rpow_le_rpow (hpos i).le (hdt i) ha.le
        rw [Real.rpow_add (hpos i) 1 a,Real.rpow_one]
        nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hC (hpos i).le)]
      _ = _ := by rw [← Finset.mul_sum,hsum]
  refine ⟨?_,?_⟩
  · convert hh.1 using 1
    funext ω
    rw [hQ,hmsum]
  · simpa only [hQ,hmsum] using hh.2.trans hB

end ProSto.Brownian
