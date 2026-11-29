import ProSto.Martingales.ContinuousLocalDyadicLeftActualLimit
import ProSto.Martingales.ContinuousLocalSimpleLeftSumAlgebra

/-! Actual finite-horizon physical dyadic left-sum processes. Their terminal
values are the previously completed actual sums; their martingale, adaptation
and continuity are derived on the original space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_simpleLeftSum_prefix {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N L : ℕ) (hNL : N ≤ L)
    (t : ℝ≥0) (ht : t ≤ a N) (ω : Ω) :
    continuousLocal_simpleLeftSum M a N t ω=continuousLocal_simpleLeftSum M a L t ω := by
  unfold continuousLocal_simpleLeftSum
  apply Finset.sum_subset (Finset.range_mono hNL)
  intro i hiL hiN
  have hNi : N ≤ i := Nat.le_of_not_gt (fun hi => hiN (Finset.mem_range.mpr hi))
  have hti : t ≤ a i := ht.trans (ha hNi)
  simp [min_eq_left hti,min_eq_left (hti.trans (ha (Nat.le_succ i)))]

def continuousLocal_physicalLeftProcess {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T n : ℕ) : ℝ≥0 → Ω → ℝ :=
  continuousLocal_simpleLeftSum M (continuousLocal_physicalDyadicTime n) (T*(2 : ℕ)^n)

lemma continuousLocal_physicalLeftProcess_terminal {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T n : ℕ) : continuousLocal_physicalLeftProcess M T n (T : ℝ≥0)=
      continuousLocal_physicalTerminalLeftSum M T n := by
  have he := continuousLocal_gridLeftTransform_eq M (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) (T*(2 : ℕ)^n)
  rw [continuousLocal_physicalDyadicTime_integer_horizon] at he
  exact he.symm

lemma continuousLocal_physicalLeftProcess_consistent {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T S n : ℕ) (hTS : T ≤ S) (t : ℝ≥0) (ht : t ≤ (T : ℝ≥0)) :
    continuousLocal_physicalLeftProcess M T n t=continuousLocal_physicalLeftProcess M S n t := by
  funext ω
  apply continuousLocal_simpleLeftSum_prefix M (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) (T*(2 : ℕ)^n) (S*(2 : ℕ)^n)
    (Nat.mul_le_mul_right _ hTS)
  simpa only [continuousLocal_physicalDyadicTime_integer_horizon] using ht

lemma continuousLocal_simpleLeftSum_continuous {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) (hc : Continuous (fun t => M t ω)) :
    Continuous (fun t => continuousLocal_simpleLeftSum M a N t ω) := by
  unfold continuousLocal_simpleLeftSum
  apply continuous_finset_sum
  intro i hi
  exact continuous_const.mul ((hc.comp (continuous_id.min continuous_const)).sub
    (hc.comp (continuous_id.min continuous_const)))

 theorem continuousLocal_physicalLeftProcess_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T n : ℕ) :
    Martingale (continuousLocal_physicalLeftProcess M T n) F P :=
  continuousLocal_simpleLeftSum_martingale hM (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) K
    (hbM.mono (fun ω hω t => by simpa only [Real.norm_eq_abs] using hω t)) (T*(2 : ℕ)^n)

lemma continuousLocal_physicalLeftProcess_memLp_two {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T n : ℕ) (t : ℝ≥0) :
    MemLp (continuousLocal_physicalLeftProcess M T n t) 2 P :=
  continuousLocal_simpleLeftSum_memLp_two hM (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) K hK
    (hbM.mono (fun ω hω t => by simpa only [Real.norm_eq_abs] using hω t)) (T*(2 : ℕ)^n) t

end
end ProSto.Martingales
