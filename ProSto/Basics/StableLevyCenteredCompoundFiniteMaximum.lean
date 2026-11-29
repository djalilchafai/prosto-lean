import ProSto.Basics.StableLevyCenteredCompoundGridMaximum
import ProSto.Basics.StableLevyFiniteMaximumLp
import ProSto.Basics.StableLevyFiniteObservationSchedule

/-! The actual maximum estimate on arbitrary finite observation sets,
including repetitions, unordered observations, and the empty family. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

def stableLevyCenteredCompoundFiniteMaximum (μ : Measure ℝ) (rate : ℝ)
    (u : ℕ → ℝ≥0) (I : Finset ℕ) (ω : StableLevyCompoundPathSample) : ℝ≥0∞ :=
  I.sup (fun i => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω (u i))^2))

theorem stableLevyCenteredCompound_finite_maximum_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ))
    (T : ℝ≥0) (u : ℕ → ℝ≥0) (I : Finset ℕ) (hT : ∀ i ∈ I,u i ≤ T) :
    (∫⁻ ω,stableLevyCenteredCompoundFiniteMaximum μ rate u I ω ∂stableLevyCompoundPathInput μ rate) ≤
      ENNReal.ofReal (4*rate*(T : ℝ)*(∫ x : ℝ,x^2 ∂μ)) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let k := stableLevyObservationCount I u
  let v := stableLevyObservationSchedule I u
  let t : ℕ → ℝ≥0 := fun j => v ⟨min j k,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have ht : Monotone t := fun i j hij => stableLevyObservationSchedule_mono I u (min_le_min_right k hij)
  have ht0 : t 0 = 0 := stableLevyObservationSchedule_zero I u
  have hEnd : t (k+1) ≤ T := by
    have he : t (k+1) = v (Fin.last k) := by
      change v _ = v _
      congr 1
      apply Fin.ext
      simp
    rw [he]
    have hh := (stableLevyObservationOrder I u (Fin.last k)).property
    change v (Fin.last k) ∈ insert 0 (I.image u) at hh
    rcases Finset.mem_insert.mp hh with hz | hh
    · rw [hz];exact bot_le
    · rcases Finset.mem_image.mp hh with ⟨i,hi,he⟩
      exact he ▸ hT i hi
  let Y : ℕ → StableLevyCompoundPathSample → ℝ := fun j ω => stableLevyCenteredCompoundPath μ rate ω (t (j+1))
  let M := doobFiniteMaximum (fun j ω => |Y j ω|) k
  have hM2 : MemLp M 2 Q := stableLevy_finite_maximum_memLp Q Y
    (fun j => stableLevyCenteredCompoundPath_measurable μ rate _) (fun j => stableLevyCenteredCompoundPath_memLp μ rate hr b hb _) k
  have hMb : (∫ ω,(M ω)^2 ∂Q) ≤ 4*rate*(T : ℝ)*(∫ x : ℝ,x^2 ∂μ) := by
    apply (stableLevyCenteredCompoundPath_grid_maximum_second μ rate hr b hb t ht ht0 k).trans
    have he : 0 ≤ ∫ x : ℝ,x^2 ∂μ := integral_nonneg (fun x => sq_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_right (show (t (k+1) : ℝ) ≤ (T : ℝ) from hEnd) (mul_nonneg hr.le he)]
  have hpoint (ω : StableLevyCompoundPathSample) : stableLevyCenteredCompoundFiniteMaximum μ rate u I ω ≤ ENNReal.ofReal ((M ω)^2) := by
    apply Finset.sup_le
    intro i hi
    let l := stableLevyObservationPosition I u ⟨i,hi⟩
    have hl : v l = u i := stableLevyObservationPosition_time I u ⟨i,hi⟩
    have habs : |stableLevyCenteredCompoundPath μ rate ω (u i)| ≤ M ω := by
      by_cases hz : l.val = 0
      · have hzero : l = 0 := Fin.ext hz
        have hv0 : v 0 = 0 := stableLevyObservationSchedule_zero I u
        rw [← hl,hzero,hv0,stableLevyCenteredCompoundPath_zero,abs_zero]
        exact stableLevy_finite_maximum_nonneg Y k ω
      · have hj : l.val-1 ≤ k := by have := l.isLt;omega
        have htime : t ((l.val-1)+1) = u i := by
          change v _ = u i
          rw [← hl]
          congr 1
          apply Fin.ext
          dsimp only
          have := l.isLt
          omega
        rw [← htime]
        exact doobSource_coordinate_le_maximum (fun j ω => |Y j ω|) ω (l.val-1) k hj
    apply ENNReal.ofReal_le_ofReal
    have hp := mul_nonneg (sub_nonneg.mpr habs)
      (add_nonneg (stableLevy_finite_maximum_nonneg Y k ω) (abs_nonneg (stableLevyCenteredCompoundPath μ rate ω (u i))))
    nlinarith [sq_abs (stableLevyCenteredCompoundPath μ rate ω (u i))]
  calc
    _ ≤ ∫⁻ ω,ENNReal.ofReal ((M ω)^2) ∂Q := lintegral_mono hpoint
    _ = ENNReal.ofReal (∫ ω,(M ω)^2 ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal hM2.integrable_sq (Eventually.of_forall (fun ω => sq_nonneg (M ω)))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hMb

end ProSto.Basics
