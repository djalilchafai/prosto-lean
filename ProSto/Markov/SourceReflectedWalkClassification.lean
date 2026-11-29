import ProSto.Markov.SourceReflectedWalkInvariantLaw
import ProSto.Markov.FosterNonnegativeCriterion
import ProSto.Markov.SuperharmonicDefectGreenBound

/-! Foster drift, critical recurrence and outward transience of the
reflected nearest-neighbour walk. French Markov lines 1997–2000. -/
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Markov

private theorem reflected_row (p : ℝ≥0) (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' j,reflectedWalkKernel p n j*f j)=(p:ℝ≥0∞)*f (n+1) + ((1-p:ℝ≥0):ℝ≥0∞)*f (n-1) := by
  cases n <;> simp [reflectedWalkKernel,add_mul,ite_mul,ENNReal.tsum_add]

theorem reflected_walk_foster_drift (p : ℝ≥0) (hp : 0<p) (h1 : p<1) (hin : (p:ℝ)<1/2) :
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p hp h1).1
    let ε := 1-2*(p:ℝ)
    0<ε ∧ (∑' j,K 0 j*(j:ℝ≥0∞))=p ∧
    (∀ n : ℕ,0<n → ENNReal.ofReal ε+(∑' j,K n j*(j:ℝ≥0∞))=n) ∧
    (∀ x,chapterPositiveRecurrent K hr x) := by
  intro K hr ε
  let q : ℝ≥0 := 1-p
  let e : ℝ≥0 := ⟨ε,by dsimp [ε]; linarith⟩
  have hq : (q:ℝ)=1-(p:ℝ) := by rw [show q=1-p from rfl,NNReal.coe_sub h1.le]; rfl
  have ze : (∑' j,K 0 j*(j:ℝ≥0∞))=p := by simp [K,reflected_row]
  have drift (n : ℕ) (hn : 0<n) : ENNReal.ofReal ε+(∑' j,K n j*(j:ℝ≥0∞))=n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [reflected_row,show ENNReal.ofReal ε=(e:ℝ≥0∞) from @ENNReal.ofReal_coe_nnreal e]
    change (e:ℝ≥0∞) + ((p:ℝ≥0∞)*(↑(k+2:ℕ):ℝ≥0∞) + (q:ℝ≥0∞)*(k:ℝ≥0∞))=↑(k+1:ℕ)
    exact_mod_cast (show e+(p*(k+2)+q*k)=k+1 by
      apply NNReal.eq
      push_cast
      rw [hq]
      change (1-2*(p:ℝ))+((p:ℝ)*(↑k+2)+(1-p)*↑k)=↑k+1
      ring)
  have he : 0<ε := by dsimp [ε]; linarith
  have h := foster_nonnegative_source_theorem K hr (reflected_walk_transition p hp h1).2.2.2.2
    {0} (finite_singleton _) (singleton_nonempty _) (fun j => (j:ℝ≥0)) ε he
    (by rintro x rfl; simpa using ze.trans_lt ENNReal.coe_lt_top)
    (by intro x hx; simpa using (drift x (Nat.pos_of_ne_zero hx)).le)
  exact ⟨he,ze,drift,fun x => ⟨(sourceStateRecurrent_iff_actual_return K hr x).mpr (h.1 x),h.2 x⟩⟩

theorem reflected_walk_outward_transient (p : ℝ≥0) (hp : 0<p) (h1 : p<1) (hout : 1/2<(p:ℝ)) :
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p hp h1).1
    ∀ x,sourceStateTransient K hr x := by
  intro K hr
  let q : ℝ≥0 := 1-p
  let r := q/p
  let H := fun n : ℕ => ((r^n : ℝ≥0):ℝ≥0∞)
  have qp : q<p := by change ((1-p:ℝ≥0):ℝ)<(p:ℝ);rw [NNReal.coe_sub h1.le,NNReal.coe_one];linarith
  have pq : p+q=1 := add_tsub_cancel_of_le h1.le
  have pr : p*r=q := by dsimp [r]; rw [mul_comm,div_mul_cancel₀ _ hp.ne']
  have delt : q+q+(p-q)=1 := by rw [add_assoc,add_tsub_cancel_of_le qp.le,add_comm,pq]
  have defic (n : ℕ) : (∑' j,K n j*H j) + (if n=0 then ((p-q:ℝ≥0):ℝ≥0∞) else 0)=H n := by
    rw [reflected_row]
    cases n with
    | zero =>
      simp only [H,pow_zero,pow_one,ENNReal.coe_one,Nat.zero_add,Nat.zero_sub,ite_true,mul_one]
      exact_mod_cast (show p*r+q+(p-q)=1 by rw [pr,delt])
    | succ n =>
      simp only [H,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_ne_zero,ite_false,add_zero]
      exact_mod_cast (show p*r^(n+2)+q*r^n=r^(n+1) by
        calc
          _=q*r^(n+1)+p*r^(n+1) := by
            have shift (k : ℕ) : p*r^(k+1)=q*r^k := by rw [pow_succ',←mul_assoc,pr]
            rw [shift (n+1),shift n]
          _=_ := by rw [←add_mul,add_comm q p,pq,one_mul])
  have hg := kernelGreen_diag_finite_of_strict_harmonic_defect K H 0 ((p-q:ℝ≥0):ℝ≥0∞)
    (ENNReal.coe_pos.mpr (tsub_pos_of_lt qp)) (by simp [H]) defic
  have ht := irreducible_transient_of_transient_state K hr (reflected_walk_transition p hp h1).2.2.2.2
    0 (canonicalReturnProbability_lt_one_of_green_diag_finite K hr 0 hg)
  exact ht

/-- Folding the fair integer walk across the edge from −1 to 0 gives a
lower bound on the reflected diagonal Green sum. -/
theorem reflected_walk_fair_null :
    let p : ℝ≥0 := 1/2
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p (by norm_num) (by norm_num)).1
    ∀ x,chapterNullRecurrent K hr x := by
  intro p K hr
  let a : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
  have pa : (p:ℝ≥0∞)=a := by norm_num [p,a,one_div]
  have qa : ((1-p:ℝ≥0):ℝ≥0∞)=a := by norm_num [p,a,one_div]
  let fold := fun z : ℤ => if 0≤z then z.toNat else (-z-1).toNat
  have fsym (i j : ℕ) : K i j=K j i := by
    simp only [K,reflectedWalkKernel,pa,qa]
    split_ifs <;> first | omega | simp_all
  have zcol (z y : ℤ) : symmetricIntegerWalkKernel z y =
      (if z=y-1 then a else 0)+(if z=y+1 then a else 0) := by
    rw [symmetricIntegerWalkKernel,integerWalkStepKernel_diagonals,ENNReal.one_sub_inv_two]
    split_ifs <;> first | omega | simp_all [a]
  have refl (n j : ℕ) : countableKernelPower K (n+1) 0 j =
      a*countableKernelPower K n 0 (j+1)+a*countableKernelPower K n 0 (j-1) := by
    change (∑' i,countableKernelPower K n 0 i * K i j)=_
    calc
      _=∑' i,K j i*countableKernelPower K n 0 i := tsum_congr fun i => by rw [fsym i j,mul_comm]
      _=_ := by rw [reflected_row,pa,qa]
  have zrec (n : ℕ) (j : ℤ) : countableKernelPower symmetricIntegerWalkKernel (n+1) 0 j =
      a*countableKernelPower symmetricIntegerWalkKernel n 0 (j-1)+a*countableKernelPower symmetricIntegerWalkKernel n 0 (j+1) := by
    change (∑' i,countableKernelPower symmetricIntegerWalkKernel n 0 i * symmetricIntegerWalkKernel i j)=_
    simp only [zcol,mul_add,mul_ite,mul_zero,ENNReal.tsum_add]; simp [mul_comm]
  have le (n : ℕ) (z : ℤ) : countableKernelPower symmetricIntegerWalkKernel n 0 z≤countableKernelPower K n 0 (fold z) := by
    induction n generalizing z with
    | zero =>
      by_cases hz : z=0
      · subst z; simp [countableKernelPower,fold]
      · simp [countableKernelPower,Ne.symm hz]
    | succ n ih =>
      rw [zrec,refl]
      have l := mul_le_mul_right (ih (z-1)) a
      have r := mul_le_mul_right (ih (z+1)) a
      apply (add_le_add l r).trans_eq
      by_cases hz : 0≤z
      · have h₁ : fold (z-1)=fold z-1 := by dsimp [fold]; split_ifs <;> omega
        have h₂ : fold (z+1)=fold z+1 := by dsimp [fold]; split_ifs <;> omega
        rw [h₁,h₂,add_comm]
      · have h₁ : fold (z-1)=fold z+1 := by dsimp [fold]; split_ifs <;> omega
        have h₂ : fold (z+1)=fold z-1 := by dsimp [fold]; split_ifs <;> omega
        rw [h₁,h₂]
  have green : kernelGreenPotential K 0 0=⊤ := top_unique (by
    rw [←symmetric_integer_walk_green_infinite]
    exact ENNReal.tsum_le_tsum (fun n => by simpa [fold] using le n 0))
  have rec0 := (sourceStateRecurrent_iff_green K hr 0).mpr green
  have hi := (reflected_walk_transition p (by norm_num [p]) (by norm_num [p])).2.2.2.2
  have μ := reflected_walk_weight_invariance p (by norm_num [p]) (by norm_num [p])
  intro x
  have hx := sourceStateRecurrent_of_leads K hr rec0 (hi 0 x)
  have mass : (reflectedWalkMeasure p) univ=⊤ := not_lt_top_iff.mp (fun hf => by
    have h := μ.2.2.2.2.mp hf
    norm_num [p] at h)
  refine ⟨hx,?_⟩
  have d := positive_null_invariant_measure_dichotomy K hr hi (fun y => (sourceStateRecurrent_iff_actual_return K hr y).mp
    (sourceStateRecurrent_of_leads K hr rec0 (hi 0 y))) x
  rcases d.2 with pos|null
  · exact ((pos.2.1 _ μ.2.1).ne mass).elim
  · exact (null.1 x).2

theorem reflected_walk_all_parameter_trichotomy (p : ℝ≥0) (hp : 0<p) (h1 : p<1) (x : ℕ) :
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p hp h1).1
    (chapterPositiveRecurrent K hr x ↔ (p:ℝ)<1/2) ∧
    (chapterNullRecurrent K hr x ↔ (p:ℝ)=1/2) ∧
    (sourceStateTransient K hr x ↔ 1/2<(p:ℝ)) := by
  intro K hr
  have incompatible_null (h : chapterPositiveRecurrent K hr x) : ¬chapterNullRecurrent K hr x :=
    fun hc => h.2.ne hc.2
  have incompatible_trans (h : sourceStateRecurrent K hr x) : ¬sourceStateTransient K hr x :=
    fun ht => (sourceStateTransient_iff_not_recurrent K hr x).mp ht h
  rcases lt_trichotomy (p:ℝ) (1/2) with h|h|h
  · have pos := (reflected_walk_foster_drift p hp h1 h).2.2.2 x
    exact ⟨iff_of_true pos h,iff_of_false (incompatible_null pos) h.ne,iff_of_false (incompatible_trans pos.1) h.not_gt⟩
  · have ep : p=(1/2:ℝ≥0) := by apply NNReal.eq; simpa using h
    have nul : chapterNullRecurrent K hr x := by subst p; exact reflected_walk_fair_null x
    have np : ¬chapterPositiveRecurrent K hr x := fun w => incompatible_null w nul
    simp [nul,np,h,incompatible_trans nul.1]
  · have tr := reflected_walk_outward_transient p hp h1 h x
    have nr := (sourceStateTransient_iff_not_recurrent K hr x).mp tr
    exact ⟨iff_of_false (fun hh => nr hh.1) h.not_gt,iff_of_false (fun hh => nr hh.1) h.ne',iff_of_true tr h⟩
end ProSto.Markov
