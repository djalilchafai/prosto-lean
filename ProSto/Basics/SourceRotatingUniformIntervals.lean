import ProSto.Basics.ConvergenceRelationsFull
import Mathlib.Algebra.Order.Floor.Ring

/-! The triangularly indexed rotating-unit-interval example in `ch-rappels.tex`,
lines 369–374. Sequence index n below denotes positive source index n+1. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace ProSto.Basics

private def blockStart (b : ℕ) := (b+1)*b/2

private theorem blockStart_succ (b : ℕ) : blockStart (b+1) = blockStart b + (b+1) := by
  simpa [blockStart] using Nat.triangle_succ (b+1)

private theorem blockStart_strict : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun b => by rw [blockStart_succ]; omega

private theorem block_exists (n : ℕ) : ∃ b, n < blockStart (b+1) :=
  ⟨n, by rw [blockStart_succ]; omega⟩

private noncomputable def blockNumber (n : ℕ) : ℕ := Nat.find (block_exists n)

private theorem blockNumber_interval (n : ℕ) :
    blockStart (blockNumber n) ≤ n ∧ n < blockStart (blockNumber n + 1) := by
  refine ⟨?_,Nat.find_spec (block_exists n)⟩
  cases h : blockNumber n with
  | zero => simp [blockStart]
  | succ b =>
    have hlt : b < Nat.find (block_exists n) := by change b < blockNumber n; omega
    exact le_of_not_gt (Nat.find_min (block_exists n) hlt)

private theorem blockNumber_at (b k : ℕ) (hk : k < b+1) : blockNumber (blockStart b+k) = b := by
  apply (Nat.find_eq_iff (block_exists _)).mpr
  refine ⟨by rw [blockStart_succ]; omega,?_⟩
  intro j hj
  exact not_lt.mpr ((blockStart_strict.monotone (show j+1≤b by omega)).trans (Nat.le_add_right _ _))

private noncomputable def rotatingCell (b k : ℕ) : Set ℝ :=
  Ico ((k:ℝ)/((b:ℝ)+1)) (((k:ℝ)+1)/((b:ℝ)+1))

/-- Rotate through b+1 consecutive half-open cells, then start the finer row. -/
noncomputable def sourceRotatingUniformObservation {Ω : Type*} (U : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  (U ⁻¹' rotatingCell (blockNumber n) (n - blockStart (blockNumber n))).indicator (fun _ => 1)

/-- The actual index in the printed formula is m(m−1)/2+k+1. Lean's
zero-based sequence index removes the final +1. -/
theorem source_rotating_uniform_index {Ω : Type*} (U : Ω → ℝ) (m k : ℕ)
    (hm : 1 ≤ m) (hk : k < m) :
    sourceRotatingUniformObservation U (m*(m-1)/2+k) =
      (U ⁻¹' Ico ((k:ℝ)/m) (((k:ℝ)+1)/m)).indicator (fun _ => (1:ℝ)) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change sourceRotatingUniformObservation U (blockStart b+k) = _
  rw [sourceRotatingUniformObservation,blockNumber_at b k hk,Nat.add_sub_cancel_left]
  simp [rotatingCell]

private theorem rotatingCell_iff (x : ℝ) (b k : ℕ) :
    x ∈ rotatingCell b k ↔ (k:ℝ) ≤ x*((b:ℝ)+1) ∧ x*((b:ℝ)+1) < (k:ℝ)+1 := by
  have h : 0 < (b:ℝ)+1 := by positivity
  exact and_congr (div_le_iff₀ h) (lt_div_iff₀ h)

/-- Each cell has the exact printed probability 1/m under the original uniform
observation. On the common full-measure event 0≤U<1, the sequence visits both
indicator values infinitely often and therefore has no real limit. -/
theorem source_rotating_uniform_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ) (hm : Measurable U)
    (hu : HasLaw U (volume.restrict (Icc 0 1)) P) :
    let X := sourceRotatingUniformObservation U
    (∀ m k : ℕ, 1 ≤ m → k < m → P.real {ω | X (m*(m-1)/2+k) ω = 1} = 1/(m:ℝ)) ∧
    SourceProbabilityConverges P X 0 ∧
    ∀ᵐ ω ∂P, (∃ᶠ n in atTop, X n ω = 0) ∧ (∃ᶠ n in atTop, X n ω = 1) ∧
      ¬ ∃ z : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 z) := by
  intro X
  have hcell (b k : ℕ) (hk : k < b+1) : P.real (U ⁻¹' rotatingCell b k) = 1/((b:ℝ)+1) := by
    have hp : P (U ⁻¹' rotatingCell b k) = (volume.restrict (Icc 0 1)) (rotatingCell b k) :=
      hu.measure_eq measurableSet_Ico
    have hsub : rotatingCell b k ⊆ Icc 0 1 := fun x h => ⟨(by positivity : 0 ≤ (k:ℝ)/(b+1)).trans h.1,
      h.2.le.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show k+1 ≤ b+1 by omega)))⟩
    rw [measureReal_def,hp,Measure.restrict_apply (show MeasurableSet (rotatingCell b k) from measurableSet_Ico),
      inter_eq_left.mpr hsub,rotatingCell,Real.volume_Ico]
    rw [← sub_div,add_sub_cancel_left,ENNReal.toReal_ofReal (by positivity)]
  have hindex (b k : ℕ) (hk : k<b+1) : X (blockStart b+k) = (U ⁻¹' rotatingCell b k).indicator (fun _ => 1) := by
    change sourceRotatingUniformObservation U (blockStart b+k) = _
    rw [sourceRotatingUniformObservation,blockNumber_at b k hk,Nat.add_sub_cancel_left]
  have hevent (b k : ℕ) (hk : k<b+1) : {ω | X (blockStart b+k) ω = 1} = U ⁻¹' rotatingCell b k := by
    ext ω
    rw [hindex b k hk]
    by_cases h : ω ∈ U ⁻¹' rotatingCell b k
    · simp only [mem_ofPred_eq,indicator_of_mem h,h]
    · simp only [mem_ofPred_eq,indicator_of_notMem h,h,zero_ne_one]
  have ht : Tendsto blockNumber atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ⟨blockStart B,fun n hn => ?_⟩
    have hh := (blockNumber_interval n).2
    by_contra! h
    exact (not_lt.mpr ((blockStart_strict.monotone (show blockNumber n+1 ≤ B by omega)).trans hn)) hh
  refine ⟨?_,?_,?_⟩
  · intro m k hm' hk
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    change P.real {ω | X (blockStart b+k) ω = 1} = _
    rw [hevent b k hk,hcell _ _ hk,Nat.cast_succ]
  · intro ε hε
    apply squeeze_zero (fun n => measureReal_nonneg) _ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht)
    intro n
    let b := blockNumber n
    let k := n-blockStart b
    have ⟨hlo,hhi⟩ := blockNumber_interval n
    change blockStart b ≤ n at hlo
    change n < blockStart (b+1) at hhi
    rw [blockStart_succ] at hhi
    have hk : k<b+1 := by dsimp [k]; omega
    change P.real _ ≤ 1/((b:ℝ)+1)
    rw [← hcell b k hk]
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro ω hω
    by_contra hw
    change ε ≤ |(U ⁻¹' rotatingCell b k).indicator (fun _ => (1:ℝ)) ω-0| at hω
    simp [indicator_of_notMem hw,hε.not_ge] at hω
  · have hu0 : P (U ⁻¹' Ico 0 1) = (volume.restrict (Icc (0:ℝ) 1)) (Ico 0 1) := hu.measure_eq measurableSet_Ico
    have hs : U ⁻¹' Ico 0 1 ∈ ae P := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_Ico.preimage hm)).mpr
      rw [hu0,Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr Ico_subset_Icc_self,Real.volume_Ico]
      norm_num
    filter_upwards [hs] with ω hω
    have hU : U ω ∈ Ico 0 1 := hω
    have both (b : ℕ) (hb : 1≤b) :
        (∃ k<b+1, X (blockStart b+k) ω = 1) ∧ (∃ k<b+1, X (blockStart b+k) ω = 0) := by
      let z := U ω*((b:ℝ)+1)
      let k := ⌊z⌋₊
      have hpos : 0<(b:ℝ)+1 := by positivity
      have hz : 0≤z := mul_nonneg hU.1 hpos.le
      have hk : k<b+1 := (Nat.floor_lt hz).mpr (by simpa [z] using mul_lt_mul_of_pos_right hU.2 hpos)
      have hlo : (k:ℝ) ≤ z := Nat.floor_le hz
      have hhi : z < (k:ℝ)+1 := Nat.lt_floor_add_one z
      have hhit : ω ∈ U ⁻¹' rotatingCell b k := (rotatingCell_iff _ _ _).mpr ⟨hlo,hhi⟩
      refine ⟨⟨k,hk,by rw [hindex b k hk,indicator_of_mem hhit]⟩,?_⟩
      let j := if k=0 then 1 else 0
      have hj : j<b+1 := by dsimp [j]; split_ifs <;> omega
      have hjn : j≠k := by dsimp [j]; split_ifs <;> omega
      have hjm : ω ∉ U ⁻¹' rotatingCell b j := by
        intro hh
        obtain ⟨hl,hr⟩ := (rotatingCell_iff _ _ _).mp hh
        change (j:ℝ)≤z at hl
        change z < (j:ℝ)+1 at hr
        rcases lt_or_gt_of_ne hjn with h|h
        · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
          linarith
        · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
          linarith
      exact ⟨j,hj,by rw [hindex b j hj,indicator_of_notMem hjm]⟩
    have hi (N : ℕ) : ∃ n≥N, X n ω=1 := by
      obtain ⟨k,_,hk⟩ := (both (N+1) (by omega)).1
      exact ⟨_,by rw [blockStart_succ]; omega,hk⟩
    have h0 (N : ℕ) : ∃ n≥N, X n ω=0 := by
      obtain ⟨k,_,hk⟩ := (both (N+1) (by omega)).2
      exact ⟨_,by rw [blockStart_succ]; omega,hk⟩
    have ho := frequently_atTop.mpr hi
    have hz := frequently_atTop.mpr h0
    refine ⟨hz,ho,?_⟩
    rintro ⟨z,hz'⟩
    have he0 : z=0 := tendsto_nhds_unique_of_frequently_eq hz' tendsto_const_nhds hz
    have he1 : z=1 := tendsto_nhds_unique_of_frequently_eq hz' tendsto_const_nhds ho
    linarith

end ProSto.Basics
