import ProSto.Martingales.SourceGamblerRuinWalk
import ProSto.Martingales.SourceThreeSuccessBlocks
import Mathlib.Analysis.SpecificLimits.Normed

/-! The original two-barrier time is dominated by a geometric number of blocks. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

omit m in
theorem source_ruin_walk_until_exit (Z : ℕ → Ω → ℝ) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (ω : Ω) (hs : ∀ n, Z n ω=1 ∨ Z n ω = -1) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    (∀ n : ℕ, (n : WithTop ℕ) < T ω → -(a:ℝ) < S n ω ∧ S n ω < b) ∧
      ∀ k, (∀ j : Fin (a+b), Z ((a+b)*k+j.val) ω=1) → T ω ≤ (((a+b)*(k+1):ℕ):WithTop ℕ) := by
  intro S T
  let Y (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, if Z i ω=1 then 1 else -1
  have castY (n) : (Y n : ℝ)=S n ω := by
    simp only [Y,Int.cast_sum,S,simpleWalkPath]
    apply Finset.sum_congr rfl
    intro i _
    rcases hs i with h|h <;> norm_num [h]
  have before (n : ℕ) (hn : (n:WithTop ℕ)<T ω) : -(a:ℤ)<Y n ∧ Y n<b := by
    induction n with
    | zero => simpa [Y] using (show -(a:ℤ)<0 ∧ (0:ℤ)<b by omega)
    | succ n ih =>
      have hprev := ih (lt_trans (by exact_mod_cast Nat.lt_succ_self n) hn)
      have exclude : S (n+1) ω ∉ ({-(a:ℝ),(b:ℝ)} : Set ℝ) :=
        fun hh => hn.not_ge (hittingAfter_le_of_mem (Nat.succ_pos n) hh)
      have lo : Y (n+1) ≠ -(a:ℤ) := by
        intro he; apply exclude; left; rw [←castY,he]; simp
      have up : Y (n+1) ≠ (b:ℤ) := by
        intro he; apply exclude; right; rw [←castY,he]; simp
      have step : Y (n+1) = Y n + (if Z n ω=1 then 1 else -1) := by simp [Y,Finset.sum_range_succ]
      split at step <;> omega
  have inside (n : ℕ) (hn : (n:WithTop ℕ)<T ω) : -(a:ℝ)<S n ω ∧ S n ω<b := by
    rw [←castY]; exact_mod_cast before n hn
  refine ⟨inside,?_⟩
  intro k hk
  let N := a+b
  by_contra! ht
  have hs₀ := inside (N*k) (lt_of_le_of_lt (by exact_mod_cast Nat.mul_le_mul_left N (Nat.le_succ k)) ht)
  have hs₁ := inside (N*(k+1)) ht
  have run (j : ℕ) (hj : j ≤ N) : S (N*k+j) ω = S (N*k) ω + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he := hk (⟨j,hj⟩ : Fin N)
      have hrec : S (N*k+j+1) ω = S (N*k+j) ω + Z (N*k+j) ω := by simp [S,simpleWalkPath,Finset.sum_range_succ]
      rw [←Nat.add_assoc,hrec,ih (by omega),he]; push_cast; ring
  have hh := run N le_rfl
  rw [Nat.mul_add,Nat.mul_one] at hs₁
  dsimp [N] at hh hs₀ hs₁
  push_cast at hh
  linarith

theorem source_geometric_nat_memLp_two (q : unitInterval) (hq : 0 < (q:ℝ)) :
    MemLp (fun k : ℕ => (k:ℝ)) 2 (geometricMeasure q) := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  have hne : q≠0 := fun he => (show (q:ℝ)≠0 from hq.ne') (congrArg Subtype.val he)
  apply (integrable_geometricMeasure_iff hne).mpr
  have hlt : ‖1-(q:ℝ)‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.prop.2)]; linarith
  have hh := (summable_pow_mul_geometric_of_norm_lt_one 2 hlt).mul_right (q:ℝ)
  convert hh using 1
  ext k
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (k:ℝ))]
  ring

theorem source_ruin_geometric_exit_time (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0 < (p:ℝ))
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a:ℝ),(b:ℝ)} 1
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let N := a+b
    let K := fun ω => Gaussian.rejectionSamplerIndex ({fun _ : Fin N => (1:ℝ)} : Set (Fin N → ℝ))
      (fun k j => Z (N*k+j.val) ω)
    HasLaw K (geometricMeasure (p^N)) P ∧
      (∀ᵐ ω ∂P, T ω ≤ ((N*(K ω+1):ℕ):WithTop ℕ) ∧ T ω ≠ ⊤ ∧
        (stoppedValue S T ω = -(a:ℝ) ∨ stoppedValue S T ω = b)) ∧
      MemLp L 2 P ∧ iIndepFun (fun k ω => Z k ω-(2*p-1)) P ∧
      (∀ k, IdentDistrib (fun ω => Z k ω-(2*p-1)) (fun ω => Z 0 ω-(2*p-1)) P P) ∧
      (∀ k, (∫ ω, Z k ω-(2*p-1) ∂P)=0) ∧
      ∀ n ω, (S (n+1) ω-(n+1:ℕ)*(2*p-1)) - (S n ω-(n:ℝ)*(2*p-1)) = Z n ω-(2*p-1) := by
  intro S T L N K
  let ν := bernoulliMeasure (1:ℝ) (-1) p
  let Q := Measure.infinitePi (fun _ : Fin N => ν)
  let W := fun ω k (j : Fin N) => Z (N*k+j.val) ω
  let B := ({fun _ : Fin N => (1:ℝ)} : Set (Fin N → ℝ))
  have hW : HasLaw W (Gaussian.rejectionSamplerIidLaw Q) P :=
    source_iid_block_law P ν Z hm hi hl N (by dsimp [N];omega)
  have hB : MeasurableSet B := measurableSet_singleton _
  have hQ : Q B = ENNReal.ofReal ((p:ℝ)^N) := by
    simp [Q,B,ν,Measure.infinitePi_eq_pi,Measure.pi_singleton,ENNReal.ofReal_pow p.prop.1]
    congr 1
    norm_num
    exact ENNReal.ofReal_coe_nnreal.symm
  have hpos := hQ.trans_ne (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hp _))
  have he : Gaussian.rejectionSamplerSuccessParameter Q B = p^N := by
    apply Subtype.ext
    change (Q B).toReal = (p:ℝ)^N
    simp [hQ, ENNReal.toReal_ofReal (pow_nonneg p.prop.1 N)]
  have hK : HasLaw K (geometricMeasure (p^N)) P := he ▸
    (Gaussian.rejectionSampler_index_geometric_hasLaw Q B hB hpos).comp hW
  have hf : ∀ᵐ ω ∂P, Gaussian.rejectionSamplerFirstTime B (W ω) < ⊤ :=
    (hW.ae_iff (p:=fun w => Gaussian.rejectionSamplerFirstTime B w<⊤)
      (by have hh := Gaussian.rejectionSampler_firstTime_measurable B hB; fun_prop)).mpr
        (Gaussian.rejectionSampler_termination_ae Q B hB hpos)
  have facts := source_ruin_signed_stakes P Z hm hi p hl
  have event : ∀ᵐ ω ∂P, T ω ≤ ((N*(K ω+1):ℕ):WithTop ℕ) ∧ T ω ≠ ⊤ ∧
      (stoppedValue S T ω = -(a:ℝ) ∨ stoppedValue S T ω = b) := by
    filter_upwards [facts.2.1,hf] with ω hsign hfin
    have hfirst := Gaussian.rejectionSampler_firstTime_eq_index B (W ω) hfin
    have hwin := ((Gaussian.rejectionSampler_firstTime_eq_iff B (W ω) (K ω)).mp hfirst).1
    have bound := (source_ruin_walk_until_exit Z a b ha hb ω hsign).2 (K ω)
      (fun j => congrFun (show W ω (K ω) = fun _ => 1 from hwin) j)
    have fin : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top bound
    exact ⟨bound,fin,hittingAfter_mem_set_of_ne_top fin⟩
  have hT := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have hL : Measurable L := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    ((measurable_of_countable (WithTop.untopD 0)).comp (hT.measurable.mono hT.measurableSpace_le le_rfl))
  have hK2 : MemLp (fun ω => (K ω:ℝ)) 2 P :=
    hK.memLp_comp (source_geometric_nat_memLp_two (p^N) (pow_pos hp N))
  have hdom : MemLp (fun ω => (N:ℝ)*((K ω:ℝ)+1)) 2 P :=
    (hK2.add (memLp_const 1)).const_mul _
  have hL2 : MemLp L 2 P := hdom.mono hL.aestronglyMeasurable (by
    filter_upwards [event] with ω hω
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hω.2.1
    have le := hω.1
    change (t:WithTop ℕ)=T ω at ht
    rw [←ht] at le
    have hnat := WithTop.coe_le_coe.mp le
    change ‖(((T ω).untopD 0:ℕ):ℝ)‖ ≤ ‖(N:ℝ)*((K ω:ℝ)+1)‖
    rw [←ht]
    change ‖(t:ℝ)‖ ≤ ‖(N:ℝ)*((K ω:ℝ)+1)‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hnat)
  have hmarts := source_independent_sum_martingale P Z hm hi
    (fun k => ((facts.2.2 k).2.2.1).integrable one_le_two) 0 (2*p-1) (fun k => (facts.2.2 k).2.2.2.1)
  exact ⟨hK,event,hL2,hmarts.2.2.2.1,
    fun k => ((hl k).identDistrib (hl 0)).comp (measurable_id.sub measurable_const),hmarts.2.2.2.2.1,by simpa [S] using hmarts.2.2.1⟩

end ProSto.Martingales
