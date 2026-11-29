import ProSto.Brownian.KolmogorovUnitModification

/-! The actual lower and upper dyadic chains from the Kolmogorov proof,
French lines 1539–1563. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Brownian

/-- Grid points as real numbers. -/
def kolmogorovGridPoint (n k : ℕ) : ℝ := k / (2 : ℝ)^n

def kolmogorovCeilIndex (n : ℕ) (t : unitInterval) : ℕ := ⌈(t : ℝ)*2^n⌉₊

/-- The lower and upper approximations are the displayed floor and ceiling quotients. -/
def kolmogorovFloorPoint (n : ℕ) (t : unitInterval) := kolmogorovGridPoint n (kolconFloorIndex n t)
def kolmogorovCeilPoint (n : ℕ) (t : unitInterval) := kolmogorovGridPoint n (kolmogorovCeilIndex n t)

private theorem ceil_index_le (n : ℕ) (t : unitInterval) : kolmogorovCeilIndex n t ≤ 2^n := by
  apply Nat.ceil_le.mpr
  norm_cast
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  nlinarith [t.2.2, pow_pos (by norm_num : 0 < (2:ℝ)) n]

private theorem ceil_index_refine (n : ℕ) (t : unitInterval) :
    kolmogorovCeilIndex (n+1) t = 2 * kolmogorovCeilIndex n t ∨
      kolmogorovCeilIndex (n+1) t + 1 = 2 * kolmogorovCeilIndex n t := by
  let k := kolmogorovCeilIndex n t
  let j := kolmogorovCeilIndex (n+1) t
  have hk : (t : ℝ)*2^n ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) < (t : ℝ)*2^n+1 := Nat.ceil_lt_add_one (mul_nonneg t.2.1 (by positivity))
  have hj : (t : ℝ)*2^(n+1) ≤ j := Nat.le_ceil _
  have hj' : (j : ℝ) < (t : ℝ)*2^(n+1)+1 := Nat.ceil_lt_add_one (mul_nonneg t.2.1 (by positivity))
  rw [pow_succ] at hj hj'
  have ha : 2*(k:ℝ) < (j:ℝ)+2 := by nlinarith
  have hb : (j:ℝ) < 2*(k:ℝ)+1 := by nlinarith
  have ha' : 2*k < j+2 := by exact_mod_cast ha
  have hb' : j < 2*k+1 := by exact_mod_cast hb
  change j=2*k ∨ j+1=2*k
  omega

private theorem grid_double (n k : ℕ) :
    kolmogorovGridPoint (n+1) (2*k) = kolmogorovGridPoint n k := by
  simp [kolmogorovGridPoint, pow_succ]
  ring

private theorem grid_succ (n k : ℕ) :
    kolmogorovGridPoint n (k+1) = kolmogorovGridPoint n k + 1/(2:ℝ)^n := by
  simp [kolmogorovGridPoint,add_div]

/-- Each endpoint either stays fixed or moves exactly one fine-grid spacing. -/
theorem kolmogorov_dyadic_chain_steps (n : ℕ) (s t : unitInterval) :
    (kolmogorovFloorPoint (n+1) s - kolmogorovFloorPoint n s = 0 ∨
      kolmogorovFloorPoint (n+1) s - kolmogorovFloorPoint n s = 1/(2:ℝ)^(n+1)) ∧
    (kolmogorovCeilPoint n t - kolmogorovCeilPoint (n+1) t = 0 ∨
      kolmogorovCeilPoint n t - kolmogorovCeilPoint (n+1) t = 1/(2:ℝ)^(n+1)) := by
  constructor
  · rcases kolconFloorIndex_refine n s with h | h
    · exact .inl (by simp [kolmogorovFloorPoint,h,grid_double])
    · exact .inr (by simp [kolmogorovFloorPoint,h,grid_succ,grid_double])
  · rcases ceil_index_refine n t with h | h
    · exact .inl (by simp [kolmogorovCeilPoint,h,grid_double])
    · right
      unfold kolmogorovCeilPoint
      rw [← grid_double n, ← h, grid_succ]
      ring

private theorem chain_bracket (n : ℕ) (t : unitInterval) :
    kolmogorovFloorPoint n t ≤ (t : ℝ) ∧
    (t : ℝ) < kolmogorovFloorPoint n t + 1/(2:ℝ)^n ∧
    (t : ℝ) ≤ kolmogorovCeilPoint n t ∧
    kolmogorovCeilPoint n t < (t : ℝ) + 1/(2:ℝ)^n := by
  let x := (t : ℝ)*(2:ℝ)^n
  have hx : 0 ≤ x := mul_nonneg t.2.1 (by positivity)
  have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hf' := Nat.lt_floor_add_one x
  have hg := Nat.le_ceil x
  have hg' := Nat.ceil_lt_add_one hx
  have hp : 0 < (2:ℝ)^n := by positivity
  change (⌊x⌋₊ : ℝ)/2^n ≤ _ ∧ _ < (⌊x⌋₊ : ℝ)/2^n+1/2^n ∧ _ ≤ (⌈x⌉₊ : ℝ)/2^n ∧ (⌈x⌉₊ : ℝ)/2^n < _
  exact ⟨(div_le_iff₀ hp).mpr hf, by rw [← add_div]; exact (lt_div_iff₀ hp).mpr hf',
    (le_div_iff₀ hp).mpr hg, (div_lt_iff₀ hp).mpr (by rw [add_mul,div_mul_cancel₀ _ hp.ne']; exact hg')⟩

/-- At the printed scale both endpoints are bracketed. The lower grid points
increase to s and the upper grid points decrease to t. -/
theorem kolmogorov_dyadic_floor_ceiling_brackets (s t : unitInterval) (hst : s < t) :
    (∃ n : ℕ, 1/(2:ℝ)^(n+1) ≤ (t:ℝ)-s ∧ (t:ℝ)-s ≤ 1/(2:ℝ)^n) ∧
    (∀ n, kolconFloorIndex n s ≤ 2^n ∧ kolmogorovCeilIndex n t ≤ 2^n ∧
      kolmogorovFloorPoint n s ≤ (s:ℝ) ∧ (s:ℝ) ≤ t ∧ (t:ℝ) ≤ kolmogorovCeilPoint n t) ∧
    Monotone (fun n => kolmogorovFloorPoint n s) ∧ Antitone (fun n => kolmogorovCeilPoint n t) ∧
    Tendsto (fun n => kolmogorovFloorPoint n s) atTop (𝓝 (s:ℝ)) ∧
    Tendsto (fun n => kolmogorovCeilPoint n t) atTop (𝓝 (t:ℝ)) := by
  have hst' : (s:ℝ) < t := hst
  have hd : (t:ℝ)-s ≤ 1 := by linarith [t.2.2,s.2.1]
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (sub_pos.mpr hst') hd
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  have hz : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
  refine ⟨⟨n,by simpa only [one_div,inv_pow] using hlo.le, by simpa only [one_div,inv_pow] using hhi⟩,
    fun k => ⟨kolconFloorIndex_le k s,ceil_index_le k t,(chain_bracket k s).1,hst'.le,(chain_bracket k t).2.2.1⟩,
    monotone_nat_of_le_succ (fun k => ?_), antitone_nat_of_succ_le (fun k => ?_), ?_, ?_⟩
  · rcases (kolmogorov_dyadic_chain_steps k s t).1 with h | h <;> linarith [show 0 < 1/(2:ℝ)^(k+1) by positivity]
  · rcases (kolmogorov_dyadic_chain_steps k s t).2 with h | h <;> linarith [show 0 < 1/(2:ℝ)^(k+1) by positivity]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => (s:ℝ)-1/2^k) (h := fun _ => (s:ℝ))
    · simpa using tendsto_const_nhds.sub hz
    · exact tendsto_const_nhds
    · intro k; linarith [(chain_bracket k s).2.1]
    · exact fun k => (chain_bracket k s).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (t:ℝ)) (h := fun k => (t:ℝ)+1/2^k)
    · exact tendsto_const_nhds
    · simpa using tendsto_const_nhds.add hz
    · exact fun k => (chain_bracket k t).2.2.1
    · exact fun k => (chain_bracket k t).2.2.2.le

/-- The coarse bridge uses at most three edges; each refinement uses at
most one fine-grid edge. All bounds evaluate the supplied path itself. -/
theorem kolmogorov_floor_ceiling_edge_estimates {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) (C q : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hEdge : ∀ n i, i < 2^n → dist (f (kolmogorovGridPoint n i))
      (f (kolmogorovGridPoint n (i+1))) ≤ C*q^n)
    (s t : unitInterval) (hst : s ≤ t) (n : ℕ) (hn : (t:ℝ)-s ≤ 1/(2:ℝ)^n) :
    kolmogorovCeilPoint n t - kolmogorovFloorPoint n s ≤ (t:ℝ)-s + 2/(2:ℝ)^n ∧
    (t:ℝ)-s + 2/(2:ℝ)^n ≤ 3/(2:ℝ)^n ∧
    dist (f (kolmogorovCeilPoint n t)) (f (kolmogorovFloorPoint n s)) ≤ 3*C*q^n ∧
    ∀ k, dist (f (kolmogorovFloorPoint k s)) (f (kolmogorovFloorPoint (k+1) s)) ≤ C*q^(k+1) ∧
      dist (f (kolmogorovCeilPoint (k+1) t)) (f (kolmogorovCeilPoint k t)) ≤ C*q^(k+1) := by
  have hA : kolmogorovCeilPoint n t - kolmogorovFloorPoint n s ≤ (t:ℝ)-s + 2/(2:ℝ)^n := by
    have h := (chain_bracket n t).2.2.2
    have h' := (chain_bracket n s).2.1
    simp only [div_eq_mul_inv,one_mul] at *
    linarith
  have hB : (t:ℝ)-s + 2/(2:ℝ)^n ≤ 3/(2:ℝ)^n := by
    simp only [div_eq_mul_inv,one_mul] at *
    linarith
  refine ⟨hA,hB,?_, fun k => ?_⟩
  · let i := kolconFloorIndex n s
    let j := kolmogorovCeilIndex n t
    have hp : 0 < (2:ℝ)^n := by positivity
    have hij : i ≤ j := by
      have h : kolmogorovFloorPoint n s ≤ kolmogorovCeilPoint n t :=
        (chain_bracket n s).1.trans ((show (s:ℝ) ≤ t from hst).trans (chain_bracket n t).2.2.1)
      change (i:ℝ)/2^n ≤ (j:ℝ)/2^n at h
      exact_mod_cast (div_le_div_iff_of_pos_right hp).mp h
    have hlen : j-i ≤ 3 := by
      have h := hA.trans hB
      change (j:ℝ)/2^n-(i:ℝ)/2^n ≤ 3/2^n at h
      rw [← sub_div,div_le_div_iff_of_pos_right hp] at h
      exact_mod_cast (show ((j-i : ℕ):ℝ) ≤ 3 by rw [Nat.cast_sub hij]; exact h)
    have h := dist_le_Ico_sum_of_dist_le (f := fun k => f (kolmogorovGridPoint n k))
      (d := fun _ => C*q^n) hij (fun _ hk => hEdge _ _ (hk.trans_le (ceil_index_le n t)))
    simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at h
    change dist (f (kolmogorovGridPoint n j)) (f (kolmogorovGridPoint n i)) ≤ _
    rw [dist_comm]
    have hlen' : ((j-i:ℕ):ℝ) ≤ 3 := by exact_mod_cast hlen
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hlen' (mul_nonneg hC (pow_nonneg hq n)))
  · constructor
    · rcases kolconFloorIndex_refine k s with he | he
      · simp only [kolmogorovFloorPoint,he,grid_double,dist_self]; positivity
      · have hk := kolconFloorIndex_le (k+1) s
        rw [he] at hk
        simpa only [kolmogorovFloorPoint,he,grid_double] using
          hEdge (k+1) (2*kolconFloorIndex k s) (by omega)
    · rcases ceil_index_refine k t with he | he
      · simp only [kolmogorovCeilPoint,he,grid_double,dist_self]; positivity
      · have hk : kolmogorovCeilIndex (k+1) t < 2^(k+1) := by
          rw [pow_succ]
          have hc := ceil_index_le k t
          omega
        have hh := hEdge (k+1) _ hk
        rw [he,grid_double] at hh
        exact hh

end ProSto.Brownian
