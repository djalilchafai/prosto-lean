import ProSto.Brownian.LevyHaarDyadicCells
import ProSto.Brownian.KolmogorovDyadicFloorChain
import ProSto.Brownian.MBSLLNDyadicFloorApproximation
import Mathlib.Data.Nat.Log

/-! The exact Haar coordinates of the unit-interval time indicators. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section

namespace ProSto.Brownian

def levyHaarSequence (n : ℕ) : ActualBrownianHilbert :=
  if n=0 then brownianIntervalVector 0 1
  else levyHaarWavelet (Nat.log 2 n) (n-2^(Nat.log 2 n))

theorem levyHaarSequence_at (j k : ℕ) (hk : k < 2^j) :
    levyHaarSequence (2^j+k) = levyHaarWavelet j k := by
  have hlog : Nat.log 2 (2^j+k) = j :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp [levyHaarSequence,hlog]

theorem levyHaarSequence_orthonormal : Orthonormal ℝ levyHaarSequence := by
  have hconstant (j k : ℕ) : inner ℝ (brownianIntervalVector 0 1) (levyHaarWavelet j k) = 0 := by
    rw [levy_haar_indicator_coefficient]
    have h := levyDyadicTent_grid_zero j k 0 1 (Nat.zero_le _)
    simpa [levyDyadicPoint] using congrArg (fun x => (1/(2*(Real.sqrt 2)^j))*x) h
  constructor
  · intro i
    by_cases hi : i=0
    · subst i
      have h := brownianIntervalVector_inner 0 1 0 1
      rw [real_inner_self_eq_norm_sq] at h
      norm_num at h
      change ‖brownianIntervalVector 0 1‖ = 1
      rcases h with h|h <;> nlinarith [norm_nonneg (brownianIntervalVector 0 1)]
    · simpa [levyHaarSequence,hi] using levy_haar_wavelet_norm (Nat.log 2 i) (i-2^(Nat.log 2 i))
  · intro i k hik
    by_cases hi : i=0
    · subst i
      simpa [levyHaarSequence,Ne.symm hik] using hconstant (Nat.log 2 k) (k-2^(Nat.log 2 k))
    by_cases hk : k=0
    · subst k
      rw [real_inner_comm]
      simpa [levyHaarSequence,hi] using hconstant (Nat.log 2 i) (i-2^(Nat.log 2 i))
    simp only [levyHaarSequence,ite_eq_right hi,ite_eq_right hk]
    rcases lt_trichotomy (Nat.log 2 i) (Nat.log 2 k) with h|h|h
    · exact levyHaarWavelet_inner_finer _ _ _ _ h
    · rw [←h]
      apply levyHaarWavelet_inner_same_level
      have hp := Nat.pow_log_le_self 2 hi
      have hq := Nat.pow_log_le_self 2 hk
      rw [←h] at hq
      omega
    · rw [real_inner_comm]
      exact levyHaarWavelet_inner_finer _ _ _ _ h

def levyHaarSynthesis : lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] ActualBrownianHilbert :=
  levyHaarSequence_orthonormal.orthogonalFamily.linearIsometry

theorem levyHaarSynthesis_single (n : ℕ) :
    levyHaarSynthesis (lp.single 2 n 1) = levyHaarSequence n := by
  simp [levyHaarSynthesis,OrthogonalFamily.linearIsometry_apply_single]

private theorem cell_mem_range (j k : ℕ) (hk : k < 2^j) :
    levyDyadicCell j k ∈ levyHaarSynthesis.toLinearMap.range := by
  induction j generalizing k with
  | zero =>
    have he : k=0 := by simpa using hk
    subst k
    exact ⟨lp.single 2 0 1, by simpa [levyHaarSequence,levyDyadicCell,levyDyadicPoint] using levyHaarSynthesis_single 0⟩
  | succ j ih =>
    let m := k/2
    have hm : m < 2^j := by dsimp [m]; rw [pow_succ] at hk; omega
    let K := levyHaarSynthesis.toLinearMap.range
    have hp : levyDyadicCell j m ∈ K := ih m hm
    have hw : levyHaarWavelet j m ∈ K :=
      ⟨lp.single 2 (2^j+m) 1,(levyHaarSynthesis_single _).trans (levyHaarSequence_at j m hm)⟩
    have hd : levyDyadicCell (j+1) (2*m) - levyDyadicCell (j+1) (2*m+1) ∈ K := by
      have hd := K.smul_mem ((Real.sqrt 2)^j)⁻¹ hw
      rwa [levyHaarWavelet_cells,smul_smul,inv_mul_cancel₀ (by positivity),one_smul] at hd
    rw [← levyDyadicCell_split] at hp
    rcases (show k = 2*m ∨ k = 2*m+1 by dsimp [m]; omega) with h|h
    · rw [h]
      have hsum := K.smul_mem (1/2 : ℝ) (K.add_mem hp hd)
      convert hsum using 1
      module
    · rw [h]
      have hdiff := K.smul_mem (1/2 : ℝ) (K.sub_mem hp hd)
      convert hdiff using 1
      module

theorem levyDyadicPrefix_mem_range (j k : ℕ) (hk : k ≤ 2^j) :
    brownianIntervalVector 0 (levyDyadicPoint j k) ∈ levyHaarSynthesis.toLinearMap.range := by
  induction k with
  | zero =>
    have hz : brownianIntervalVector 0 (levyDyadicPoint j 0) = 0 := by
      apply norm_eq_zero.mp
      have h := brownianIntervalVector_inner 0 0 0 0
      rw [real_inner_self_eq_norm_sq] at h
      norm_num [levyDyadicPoint] at h ⊢
      exact h
    rw [hz]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [← brownianIntervalVector_add (levyDyadicPoint_nonneg j k)
      (levyDyadicPoint_mono j (Nat.le_succ k))]
    exact Submodule.add_mem _ (ih (by omega)) (cell_mem_range j k hk)

/-- All time indicators on [0,1] are in the range. This includes
nondyadic times by strong L² convergence of their dyadic prefixes. -/
theorem levyHaar_time_mem_range (t : unitInterval) :
    brownianIntervalVector 0 t ∈ levyHaarSynthesis.toLinearMap.range := by
  let x := fun j => levyDyadicPoint j (kolconFloorIndex j t)
  have hx (j) : x j ≤ t := by
    apply (div_le_iff₀ (show (0:ℝ)<2^j by positivity)).mpr
    exact Nat.floor_le (mul_nonneg t.2.1 (by positivity))
  have ht : Tendsto x atTop (𝓝 (t:ℝ)) := tendsto_dyadicFloorApproximation t t.2.1
  have hd (j) : dist (brownianIntervalVector 0 (x j)) (brownianIntervalVector 0 t) =
      Real.sqrt ((t:ℝ)-x j) := by
    rw [dist_comm, dist_eq_norm,←brownianIntervalVector_add (levyDyadicPoint_nonneg _ _) (hx j),
      add_sub_cancel_left,←Real.sqrt_sq (norm_nonneg _),←real_inner_self_eq_norm_sq,
      brownianIntervalVector_inner,min_self,max_self,max_eq_left (sub_nonneg.mpr (hx j))]
  apply levyHaarSynthesis.isometry.isUniformInducing.isComplete_range.isClosed.mem_of_tendsto
    (f := fun j => brownianIntervalVector 0 (x j)) (b := (atTop : Filter ℕ)) ?_
    (Filter.Eventually.of_forall fun j => levyDyadicPrefix_mem_range j _ (kolconFloorIndex_le j t))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def,hd,sub_self,Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (t:ℝ))).sub ht))

def levyHaarTimeCoordinates (t : unitInterval) : lp (fun _ : ℕ => ℝ) 2 :=
  Classical.choose (levyHaar_time_mem_range t)

theorem levyHaarTimeCoordinates_synthesis (t : unitInterval) :
    levyHaarSynthesis (levyHaarTimeCoordinates t) = brownianIntervalVector 0 t :=
  Classical.choose_spec (levyHaar_time_mem_range t)

theorem levyHaarTimeCoordinates_inner (s t : unitInterval) :
    inner ℝ (levyHaarTimeCoordinates s) (levyHaarTimeCoordinates t) = min (s:ℝ) t := by
  rw [←levyHaarSynthesis.inner_map_map,levyHaarTimeCoordinates_synthesis,
    levyHaarTimeCoordinates_synthesis,brownianIntervalVector_inner,max_self,sub_zero,
    max_eq_left (le_min s.2.1 t.2.1)]

theorem levyHaarTimeCoordinates_coefficient (t : unitInterval) (n : ℕ) :
    inner ℝ (levyHaarTimeCoordinates t) (preBrownianSequenceBasis n) =
      inner ℝ (brownianIntervalVector 0 t) (levyHaarSequence n) := by
  rw [←levyHaarSynthesis_single,←levyHaarTimeCoordinates_synthesis,
    levyHaarSynthesis.inner_map_map]
  rw [←preBrownianSequenceBasis.repr_symm_single]
  rfl

end ProSto.Brownian
