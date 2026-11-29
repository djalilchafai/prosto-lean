import ProSto.Markov.PeriodSourceTheorem

/-! Literal division, remainder and nonnegative return-time combination in the PGCD proof. -/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem source_period_euclidean_division (K : E → E → ℝ) (hk : ∀ x y,0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) (hir : RealKernelIrreducible K) (x : E) :
    let d := sourceKernelPeriod K x
    let D := PositiveRealReturnTime K x
    ∃ u v : ℕ, 0<u ∧ u∈D ∧ v∈D ∧ v=d+u ∧ d∣u ∧
      (∀ n : ℕ, 0<n → d∣n →
        let a := n/u
        let r := n%u
        let b := r/d
        n=a*u+r ∧ r<u ∧ d∣r ∧ r=b*d ∧ (r:ℤ)=(b:ℤ)*v-(b:ℤ)*u ∧
          (b≤a → n=(a-b)*u+b*v ∧ n∈D)) ∧
      ∀ n : ℕ, u*(u+d) ≤ n → d∣n → n∈D := by
  intro d D
  obtain ⟨seq,u,hm,hs,hp,hu,huD,hvD,hdu,large⟩ :=
    exists_eventually_all_positive_return_multiples K hk hr hir x
  have eg : d=returnPeriodGcd seq := sourceKernelPeriod_eq_of_enumeration K hir x seq hm hs hp
  rw [←eg] at hvD hdu large
  refine ⟨u,d+u,hu,huD,hvD,rfl,hdu,?_,large⟩
  intro n hn hdn a r b
  have decomp : n=a*u+r := by simpa [a,r,Nat.mul_comm] using (Nat.div_add_mod n u).symm
  have hmod : r<u := Nat.mod_lt n hu
  have hdr : d∣r := by
    have e : d∣a*u+r := decomp ▸ hdn
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdu a)).mp e
  have hbd : r=b*d := (Nat.div_mul_cancel hdr).symm
  have div' : (r:ℤ)=(b:ℤ)*(d+u)-(b:ℤ)*u := by rw [hbd];push_cast;ring
  refine ⟨decomp,hmod,hdr,hbd,div',?_⟩
  intro hba
  have eq : n=(a-b)*u+b*(d+u) := by
    calc n = a*u+b*d := by rw [←hbd,decomp]
         _ = (a-b)*u+b*(d+u) := by
          have e := Nat.sub_add_cancel hba
          calc a*u+b*d = (a-b+b)*u+b*d := by rw [e]
               _ = _ := by ring
  let M : AddSubmonoid ℕ :=
    { carrier := {n | n=0 ∨ n∈D}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        change a+b=0 ∨ a+b∈D
        rcases ha with rfl|ha <;> rcases hb with rfl|hb
        · exact Or.inl rfl
        · simpa only [zero_add] using Or.inr hb
        · simpa only [add_zero] using Or.inr ha
        · exact Or.inr (positiveRealReturnTime_add_closed K hk hr x ha hb) }
  have ub : u∈M := Or.inr huD
  have vb : d+u∈M := Or.inr hvD
  have ht : n∈M := by
    rw [eq]
    exact M.add_mem (by simpa [nsmul_eq_mul] using M.nsmul_mem ub (a-b))
      (by simpa [nsmul_eq_mul] using M.nsmul_mem vb b)
  exact ⟨eq,(show n=0 ∨ n∈D from ht).resolve_left hn.ne'⟩

end ProSto.Markov
