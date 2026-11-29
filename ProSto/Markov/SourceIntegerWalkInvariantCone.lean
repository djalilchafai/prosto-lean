import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.SourceIntegerWalkToeplitz
import ProSto.Markov.IntegerNearestNeighborIrreducibility

/-! All invariant measures of the nearest-neighbor walk on the integers,
including the fair walk and both directions of bias (French lines 1680–1688). -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem two_sided_uniqueness {r : ℝ} (hr : r ≠ 0) (u : ℤ → ℝ)
    (h : ∀ i, u (i+1)-u i = r*(u i-u (i-1))) (h0 : u 0=0) (h1 : u 1=0) (x : ℤ) :
    u x=0 := by
  suffices u x=0 ∧ u (x+1)=0 from this.1
  induction x using Int.induction_on with
  | zero => exact ⟨h0,by simpa using h1⟩
  | succ n ih =>
    have hs := h ((n:ℤ)+1)
    rw [add_sub_cancel_right,ih.1,ih.2] at hs
    exact ⟨ih.2,by simpa using hs⟩
  | pred n ih =>
    have hs := h (-(n:ℤ))
    rw [ih.1,ih.2] at hs
    simp only [sub_self,zero_sub,mul_neg,zero_eq_neg] at hs
    exact ⟨(mul_eq_zero.mp hs).resolve_left hr,by simpa using ih.1⟩

private theorem zpow_large {r : ℝ} (hr : 0 < r) (hd : r ≠ 1) (a : ℝ) :
    ∃ i : ℤ, a < r^i := by
  rcases lt_or_gt_of_ne hd with h|h
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a ((one_lt_inv₀ hr).mpr h)
    exact ⟨-(n:ℤ),by simpa [zpow_neg,inv_pow] using hn⟩
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a h
    exact ⟨n,by simpa using hn⟩

private theorem nonneg_coefficient {r a b : ℝ} (hr : 0 < r) (hd : r ≠ 1)
    (h : ∀ i : ℤ, 0 ≤ a+b*r^i) : 0 ≤ b := by
  by_contra! hb
  obtain ⟨i,hi⟩ := zpow_large hr hd (a/(-b))
  have := (div_lt_iff₀ (neg_pos.mpr hb)).mp hi
  linarith [h i, mul_comm (r^i) (-b)]

private theorem positive_recurrence {r : ℝ} (hr : 0 < r) (v : ℤ → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∀ i, v (i+1)-v i = r*(v i-v (i-1))) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ i, v i = a+b*r^i := by
  have geom (i : ℤ) : r^(i+1)-r^i = r*(r^i-r^(i-1)) := by
    rw [zpow_add₀ hr.ne',zpow_sub₀ hr.ne']; simp; field_simp
  constructor
  · intro hvrec
    by_cases he : r=1
    · subst r
      let d := v 1-v 0
      let u := fun i : ℤ => v i-(v 0 + i*d)
      have hu (i : ℤ) : u i=0 := by
        apply two_sided_uniqueness (r := 1) one_ne_zero u _ _ _ i
        · intro j; dsimp [u]; push_cast; linarith [hvrec j]
        · simp [u]
        · simp [u,d]
      have hf (i : ℤ) : v i=v 0+i*d := sub_eq_zero.mp (hu i)
      have hd : d=0 := by
        rcases lt_trichotomy d 0 with h|h|h
        · obtain ⟨i,hi⟩ := exists_int_gt (v 0/(-d))
          have hb := (div_lt_iff₀ (neg_pos.mpr h)).mp hi
          have := hv i; rw [hf] at this; nlinarith
        · exact h
        · obtain ⟨i,hi⟩ := exists_int_lt (-v 0/d)
          have hb := (lt_div_iff₀ h).mp hi
          have := hv i; rw [hf] at this; linarith
      exact ⟨v 0,0,hv 0,le_rfl,fun i => by simpa [hd] using hf i⟩
    · let b := (v 1-v 0)/(r-1)
      let a := v 0-b
      have hb : b*(r-1)=v 1-v 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
      let u := fun i : ℤ => v i-(a+b*r^i)
      have hf (i : ℤ) : v i=a+b*r^i := by
        apply sub_eq_zero.mp
        apply two_sided_uniqueness hr.ne' u _ _ _ i
        · intro j; dsimp [u]; nlinarith only [hvrec j,congrArg (fun z : ℝ => b*z) (geom j)]
        · simp [u,a]
        · simp [u,a]; linarith
      have hn (i : ℤ) : 0 ≤ a+b*r^i := hf i ▸ hv i
      refine ⟨a,b,?_,nonneg_coefficient hr he hn,hf⟩
      apply nonneg_coefficient (r := r) (a := b) hr he
      intro i
      have h := mul_nonneg (hn (-i)) (zpow_pos hr i).le
      rw [zpow_neg,add_mul,mul_assoc,inv_mul_cancel₀ (zpow_ne_zero i hr.ne'),mul_one] at h
      linarith
  · rintro ⟨a,b,_,_,hf⟩ i
    simp only [hf]; nlinarith only [congrArg (fun z : ℝ => b*z) (geom i)]

/-- Invariance of the actual measure, the two inward columns, the first
difference relation and the full two-parameter nonnegative cone. -/
theorem integer_walk_all_invariant_measures (p : ℝ) (hp : 0<p) (h1 : p<1) (μ : Measure ℤ)
    (hm : μ ≠ 0) (hf : ∀ i : ℤ, μ {i} ≠ ⊤) :
    let K := fun x y : ℤ => integerWalkStepKernel (ENNReal.ofReal p) x {y}
    let v := fun i : ℤ => (μ {i}).toReal
    let r := p/(1-p)
    (chapterInvariantMeasure K μ ↔ ∀ i, v i = (1-p)*v (i+1)+p*v (i-1)) ∧
    (chapterInvariantMeasure K μ ↔ ∀ i, p*(v i-v (i-1)) = (1-p)*(v (i+1)-v i)) ∧
    (chapterInvariantMeasure K μ ↔ ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ ∀ i, v i=a+b*r^i) := by
  intro K v r
  let q := 1-p
  have hq : 0<q := sub_pos.mpr h1
  have diag (x y : ℤ) : K x y = (if x=y-1 then ENNReal.ofReal p else 0) +
      (if x=y+1 then ENNReal.ofReal q else 0) := by
    dsimp [K]; rw [integerWalkStepKernel_diagonals]
    have hs : ENNReal.ofReal q = 1-ENNReal.ofReal p := by
      simp [q,ENNReal.ofReal_sub 1 hp.le]
    rw [hs]; split_ifs <;> first | omega | simp_all
  have col (i : ℤ) : (∑' x, K x i*μ {x}) = ENNReal.ofReal q*μ {i+1}+ENNReal.ofReal p*μ {i-1} := by
    simp_rw [diag,add_mul,ite_mul,zero_mul]
    rw [ENNReal.tsum_add]; simp [add_comm]
  have bal : chapterInvariantMeasure K μ ↔ ∀ i, v i=q*v (i+1)+p*v (i-1) := by
    have eqr (i : ℤ) : (∑' x, K x i*μ {x}) = μ {i} ↔ v i=q*v (i+1)+p*v (i-1) := by
      rw [col,eq_comm,← ENNReal.toReal_eq_toReal_iff' (hf _) (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)⟩)]
      simp [v, ENNReal.toReal_add,ENNReal.mul_ne_top, hf, hp.le,hq.le]
    exact ⟨fun h i => (eqr i).mp (h.2.2 i),fun h => ⟨hm,hf,fun i => (eqr i).mpr (h i)⟩⟩
  have diff : chapterInvariantMeasure K μ ↔ ∀ i, p*(v i-v (i-1))=q*(v (i+1)-v i) := by
    rw [bal]; apply forall_congr'; intro i; dsimp [q]; constructor <;> intro h <;> linarith
  refine ⟨bal,diff,?_⟩
  rw [diff,←positive_recurrence (r := r) (div_pos hp hq) v (fun _ => ENNReal.toReal_nonneg)]
  apply forall_congr'; intro i
  change _ ↔ _ = p/q * _
  rw [div_mul_eq_mul_div,eq_div_iff hq.ne',mul_comm _ q,eq_comm (a := q*_) ]


/-- For every nonsymmetric bias, the span of the finite singleton-mass
vectors of actual invariant measures has dimension two. The two generators
come from actual invariant measures and are linearly independent. -/
theorem integer_walk_biased_cone_dimension (p : ℝ) (hp : 0<p) (h1 : p<1) (hb : p≠1/2) :
    let K := fun x y : ℤ => integerWalkStepKernel (ENNReal.ofReal p) x {y}
    let r := p/(1-p)
    let C : Set (ℤ → ℝ) := {v | ∃ μ : Measure ℤ, chapterInvariantMeasure K μ ∧ ∀ i, v i=(μ {i}).toReal}
    let B : Fin 2 → (ℤ → ℝ) := ![fun _ => 1,fun i => r^i]
    (∀ x y : ℤ, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y) ∧
      (∀ k, B k ∈ C) ∧ LinearIndependent ℝ B ∧ Module.finrank ℝ (Submodule.span ℝ C) = 2 := by
  intro K r C B
  have hr : 0<r := div_pos hp (sub_pos.mpr h1)
  have hd : r ≠ 1 := by
    intro h; apply hb; dsimp [r] at h; have := (div_eq_iff (sub_ne_zero.mpr h1.ne')).mp h; linarith
  have hrch : ∀ x y : ℤ, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y := by
    apply integerNearestNeighbor_irreducible
    · intro x; simp [K,integerWalkStepKernel_diagonals,hp]
    · intro x
      have hj : x-1-x = -1 := by ring
      simp [K,integerWalkStepKernel_diagonals,hj,tsub_pos_iff_lt,ENNReal.ofReal_lt_one.mpr h1]
  have lift (v : ℤ → ℝ) (h0 : v 0=1) (hv : ∀ i, 0≤v i)
      (hrep : ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ ∀ i, v i=a+b*r^i) : v ∈ C := by
    let μ := Measure.sum fun i : ℤ => ENNReal.ofReal (v i) • Measure.dirac i
    have atom (i : ℤ) : μ {i} = ENNReal.ofReal (v i) := by
      rw [show μ {i} = _ from Measure.sum_apply _ (measurableSet_singleton i)]
      simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator_apply]
    have ha (i : ℤ) : (μ {i}).toReal = v i := by rw [atom,ENNReal.toReal_ofReal (hv i)]
    have hn : μ ≠ 0 := by
      intro hz; have h := atom 0; rw [hz,h0] at h; simpa using h
    have hf (i : ℤ) : μ {i} ≠ ⊤ := by rw [atom]; exact ENNReal.ofReal_ne_top
    refine ⟨μ,(integer_walk_all_invariant_measures p hp h1 μ hn hf).2.2.mpr ?_,fun i => (ha i).symm⟩
    simpa only [ha] using hrep
  have hB (k : Fin 2) : B k ∈ C := by
    fin_cases k
    · exact lift _ rfl (fun _ => zero_le_one) ⟨1,0,zero_le_one,le_rfl,fun _ => by simp [B]⟩
    · apply lift _ (by simp [B]) (fun i => (zpow_pos hr i).le)
      exact ⟨0,1,le_rfl,zero_le_one,fun _ => by simp [B]⟩
  have hi : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hzero := congrFun hc 0
    have hone := congrFun hc 1
    simp [B,Fin.sum_univ_two] at hzero hone
    have hmul : c 1*(r-1)=0 := by linarith
    have hz := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hd)
    fin_cases k
    · change c 0=0; linarith
    · exact hz
  have heq : Submodule.span ℝ C = Submodule.span ℝ (Set.range B) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨μ,hinv,hv⟩
      obtain ⟨a,b,_,_,hh⟩ := (integer_walk_all_invariant_measures p hp h1 μ hinv.1 hinv.2.1).2.2.mp hinv
      have he : v = a • B 0 + b • B 1 := by
        funext i; exact (hv i).trans ((hh i).trans (by simp [B,r]))
      rw [he]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.span_mono (Set.range_subset_iff.mpr hB)
  refine ⟨hrch,hB,hi,?_⟩
  rw [heq,finrank_span_eq_card hi]; rfl

end ProSto.Markov
