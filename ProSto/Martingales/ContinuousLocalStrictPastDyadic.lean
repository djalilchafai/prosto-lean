import ProSto.Martingales.ContinuousLocalPhysicalDyadicGrid

/-! Strict-past dyadic cells: positive physical times belong to exactly one
(grid_i,grid_(i+1)] cell. The actual past sample approaches every time,
including exact dyadic endpoints and zero. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

 lemma continuousLocal_strictPast_cover (n : ℕ) (t : ℝ≥0) :
    ∃ i : ℕ, t ≤ continuousLocal_physicalDyadicTime n (i+1) := by
  obtain ⟨i,hi⟩ := exists_nat_ge ((t : ℝ)*(2 : ℝ)^n)
  refine ⟨i,?_⟩
  change t ≤ ((i+1 : ℕ) : ℝ≥0)/(2 : ℝ≥0)^n
  rw [le_div_iff₀ (by positivity)]
  have hh : t*(2 : ℝ≥0)^n ≤ (i : ℝ≥0) := by exact_mod_cast hi
  exact hh.trans (by exact_mod_cast Nat.le_succ i)

 def continuousLocal_strictPastCell (n : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.find (continuousLocal_strictPast_cover n t)

 lemma continuousLocal_strictPastCell_zero (n : ℕ) : continuousLocal_strictPastCell n 0=0 :=
  (Nat.find_eq_zero _).mpr bot_le

 lemma continuousLocal_strictPastCell_upper (n : ℕ) (t : ℝ≥0) :
    t ≤ continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t+1) :=
  Nat.find_spec (continuousLocal_strictPast_cover n t)

 lemma continuousLocal_strictPastCell_lower (n : ℕ) (t : ℝ≥0) (ht : 0<t) :
    continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t)<t := by
  by_cases hj : continuousLocal_strictPastCell n t=0
  · rw [hj,continuousLocal_physicalDyadicTime_zero]
    exact ht
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hkn : k<Nat.find (continuousLocal_strictPast_cover n t) := by
      change k<continuousLocal_strictPastCell n t
      omega
    have hm := Nat.find_min (continuousLocal_strictPast_cover n t) hkn
    rw [hk]
    exact lt_of_not_ge hm

 lemma continuousLocal_strictPastCell_eq_of_mem (n : ℕ) (t : ℝ≥0) (i : ℕ)
    (hi : t ∈ Ioc (continuousLocal_physicalDyadicTime n i) (continuousLocal_physicalDyadicTime n (i+1))) :
    continuousLocal_strictPastCell n t=i := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨hi.2,?_⟩
  intro j hji
  have hh := (continuousLocal_physicalDyadicTime_mono n (show j+1 ≤ i by omega)).trans_lt hi.1
  exact not_le.mpr hh

 lemma continuousLocal_strictPastCell_gap (n : ℕ) (t : ℝ≥0) :
    0 ≤ (t : ℝ)-(continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t) : ℝ) ∧
      (t : ℝ)-(continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t) : ℝ) ≤ 1/(2 : ℝ)^n := by
  by_cases ht : t=0
  · subst t
    simp [continuousLocal_strictPastCell_zero,continuousLocal_physicalDyadicTime_zero]
  · have hp := continuousLocal_strictPastCell_lower n t (pos_iff_ne_zero.mpr ht)
    have hu := continuousLocal_strictPastCell_upper n t
    have hpr : (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t) : ℝ)<t := by exact_mod_cast hp
    have hur : (t : ℝ) ≤ (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t+1) : ℝ) := by exact_mod_cast hu
    have hs : (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t+1) : ℝ)=
        (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t) : ℝ)+1/(2 : ℝ)^n := by
      simp [continuousLocal_physicalDyadicTime,add_div]
    constructor <;> linarith

 theorem continuousLocal_strictPastCell_tendsto (t : ℝ≥0) :
    Tendsto (fun n => continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t))
      atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  have hp : Tendsto (fun n : ℕ => 1/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  have hh : Tendsto (fun n => (t : ℝ)-
      (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => (continuousLocal_strictPastCell_gap n t).1)
      (fun n => (continuousLocal_strictPastCell_gap n t).2)
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ))).sub hh

end
end ProSto.Martingales
