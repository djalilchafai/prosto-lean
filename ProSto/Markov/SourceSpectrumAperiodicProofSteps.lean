import ProSto.Markov.FiniteSpectrumPeriodFullSourceTheorem
import ProSto.Markov.SourcePeriodLongConnections

/-! Proof of clause (iii) of “Spectre et période”, implications
(a)⇒(b) and (b)⇒(c), ch-markov.tex:3735–3755, step by step, for the actual
finite irreducible stochastic matrix `K` (real powers `realKernelPower K n`,
actual period `sourceKernelPeriod K z`, complexified matrix
`finiteSourceComplexMatrix K`). -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- ch-markov.tex:3735–3737. For every state `x` there is `n_x` with
`P^{nd}(x,x)>0` for all `n ≥ n_x` (`d` the actual period), and
`N = max_x n_x` works uniformly. -/
theorem source_period_return_thresholds (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    ∃ nx : E → ℕ,(∀ x n,nx x≤n → 0<realKernelPower K (n*sourceKernelPeriod K z) x x) ∧
      ∃ N,(∀ x,nx x≤N) ∧ ∀ x n,N≤n → 0<realKernelPower K (n*sourceKernelPeriod K z) x x := by
  have h (x : E) := sourceKernelPeriod_eventual_returns K hK hrow hirr x
  choose nx hnx using h
  have hnx' (x : E) (n : ℕ) (hn : nx x≤n) : 0<realKernelPower K (n*sourceKernelPeriod K z) x x := by
    rw [← sourceKernelPeriod_eq K hK hrow hirr x z]
    exact hnx x n hn
  let N := Finset.univ.sup nx
  have hN (x : E) : nx x≤N := Finset.le_sup (f := nx) (Finset.mem_univ x)
  exact ⟨nx,hnx',N,hN,fun x n hn => hnx' x n ((hN x).trans hn)⟩

omit [Fintype E] in
/-- ch-markov.tex:3737–3738. Irreducibility: for all `x,y` there is
`n_{x,y} ≥ 1` with `P^{n_{x,y}}(x,y)>0`. -/
theorem source_irreducible_access_times (K : E → E → ℝ)
    (hirr : RealKernelIrreducible K) :
    ∃ n : E → E → ℕ,∀ x y,1≤n x y ∧ 0<realKernelPower K (n x y) x y := by
  choose n hn using hirr
  exact ⟨n,hn⟩

/-- ch-markov.tex:3738–3739. `N' = max_{x,y} n_{x,y}` bounds the chosen
access times. -/
theorem source_access_times_max (K : E → E → ℝ)
    (hirr : RealKernelIrreducible K) :
    ∃ n : E → E → ℕ,(∀ x y,1≤n x y ∧ 0<realKernelPower K (n x y) x y) ∧
      ∃ N',∀ x y,n x y≤N' := by
  obtain ⟨n,hn⟩ := source_irreducible_access_times K hirr
  refine ⟨n,hn,Finset.univ.sup (fun p : E×E => n p.1 p.2),fun x y => ?_⟩
  exact Finset.le_sup (f := fun p : E×E => n p.1 p.2) (Finset.mem_univ (x,y))

/-- ch-markov.tex:3739–3740. For an aperiodic chain, with `N` and `N'` as
above, for all `x,y` and every `m ≥ N+N'` (in particular `m=N+N'`),
`P^m(x,y) ≥ P^{n_{x,y}}(x,y) P^{m-n_{x,y}}(y,y) > 0`. -/
theorem source_aperiodic_chapman_lower_bound (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ N N' : ℕ,∃ n : E → E → ℕ,(∀ x y,1≤n x y ∧ 0<realKernelPower K (n x y) x y ∧ n x y≤N') ∧
      ∀ m,N+N' ≤ m → ∀ x y,
        realKernelPower K (n x y) x y*realKernelPower K (m-n x y) y y≤realKernelPower K m x y ∧
        0<realKernelPower K (n x y) x y*realKernelPower K (m-n x y) y y := by
  obtain ⟨nx,_,N,_,hN⟩ := source_period_return_thresholds K hK hrow hirr z
  obtain ⟨n,hn,N',hN'⟩ := source_access_times_max K hirr
  refine ⟨N,N',n,fun x y => ⟨(hn x y).1,(hn x y).2,hN' x y⟩,?_⟩
  intro m hm x y
  have hle : n x y≤ m := by have := hN' x y; omega
  have hret : 0<realKernelPower K (m-n x y) y y := by
    have := hN y (m-n x y) (by have := hN' x y; omega)
    rwa [haper,mul_one] at this
  have hc := realKernelPower_product_le_composition K hK hrow (n x y) (m-n x y) x y y
  rw [Nat.add_sub_cancel' hle] at hc
  exact ⟨hc,mul_pos (hn x y).2 hret⟩

/-- ch-markov.tex:3735, implication (a)⇒(b), following the printed proof. -/
theorem source_spectrum_aperiodic_implies_eventual_positivity (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y := by
  obtain ⟨N,N',n,_,h⟩ := source_aperiodic_chapman_lower_bound K hK hrow hirr z haper
  exact ⟨N+N',fun m hm x y => (h m hm x y).2.trans_le (h m hm x y).1⟩

/-- ch-markov.tex:3742–3747. If `e^{iθ}` is an eigenvalue of `P`, it is an
eigenvalue of `Pᵀ`; there is a nonzero row vector `v` with
`vP = e^{iθ}v`, and `vPⁿ = e^{inθ}v` for all `n`. -/
theorem source_peripheral_left_eigenvector (K : E → E → ℝ) (θ : ℝ)
    (hθ : Complex.exp (θ*Complex.I)∈spectrum ℂ (finiteSourceComplexMatrix K)) :
    Complex.exp (θ*Complex.I)∈spectrum ℂ (finiteSourceComplexMatrix K).transpose ∧
    ∃ v : E → ℂ,v≠0 ∧ (∀ x,(∑ y,(K y x : ℂ)*v y)=Complex.exp (θ*Complex.I)*v x) ∧
      ∀ n x,(∑ y,(realKernelPower K n y x : ℂ)*v y)=Complex.exp ((n : ℂ)*(θ*Complex.I))*v x := by
  refine ⟨by rwa [Matrix.spectrum_transpose],?_⟩
  obtain ⟨v,hne,hv⟩ := finiteSourceSpectrum_left_eigenvector K _ hθ
  refine ⟨v,hne,hv,fun n x => ?_⟩
  rw [finiteSource_left_eigenvector_power K v _ hv n x,Complex.exp_natCast_mul]

/-- ch-markov.tex:3747–3749. Perron–Frobenius argument: for a left
eigenvector of a modulus-one eigenvalue, `|v|Pⁿ=|v|` and, for every `x`,
`|∑_y Pⁿ(y,x)v_y| = ∑_y Pⁿ(y,x)|v_y|`. -/
theorem source_peripheral_absolute_equality (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (v : E → ℂ) (ζ : ℂ) (hζ : ‖ζ‖=1) (hv : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x) (n : ℕ) :
    (∀ x,(∑ y,realKernelPower K n y x*‖v y‖)=‖v x‖) ∧
    ∀ x,‖∑ y,(realKernelPower K n y x : ℂ)*v y‖=∑ y,realKernelPower K n y x*‖v y‖ := by
  obtain ⟨bounds,_⟩ := realKernelPower_bounds_and_convolution_summable K hK hrow
  have hvn := finiteSource_left_eigenvector_power K v ζ hv n
  have hpow : ‖ζ^n‖=1 := by simp [norm_pow,hζ]
  have ha := finiteSourcePerron_absolute_invariant (realKernelPower K n)
    (fun x y => (bounds n x y).1) (finiteSource_realKernelPower_row_sum K hrow n) v (ζ^n) hpow hvn
  refine ⟨ha,fun x => ?_⟩
  rw [ha x,hvn x,norm_mul,hpow,one_mul]

/-- ch-markov.tex:3749–3753. If all entries of `Pⁿ` are positive (`n ≥ r`),
equality in the triangle inequality forces a common phase:
there is `α ∈ ℝ` with `v = e^{iα}|v|`. -/
theorem source_peripheral_common_phase (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (v : E → ℂ) (hne : v≠0) (ζ : ℂ) (hζ : ‖ζ‖=1) (hv : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x)
    (n : ℕ) (hn : ∀ x y,0<realKernelPower K n x y) :
    ∃ α : ℝ,∀ y,v y=Complex.exp (α*Complex.I)*(‖v y‖ : ℂ) := by
  obtain ⟨ha,heq⟩ := source_peripheral_absolute_equality K hK hrow v ζ hζ hv n
  obtain ⟨x,hx⟩ : ∃ x,v x≠0 := by
    by_contra! hh
    exact hne (funext hh)
  let S : ℂ := ∑ y,(realKernelPower K n y x : ℂ)*v y
  have hSnorm : ‖S‖=‖v x‖ := (heq x).trans (ha x)
  have hSpos : 0<‖S‖ := hSnorm.symm ▸ norm_pos_iff.mpr hx
  have heq' : ‖∑ y,(realKernelPower K n y x : ℂ)*v y‖=
      ∑ y,‖(realKernelPower K n y x : ℂ)*v y‖ := by
    rw [heq x]
    apply Finset.sum_congr rfl
    intro y _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hn y x)]
  refine ⟨Complex.arg S,fun y => ?_⟩
  have hp := finiteComplex_triangle_phase (fun y => (realKernelPower K n y x : ℂ)*v y) heq' y
  change (‖S‖ : ℂ)*((realKernelPower K n y x : ℂ)*v y)=
    (‖(realKernelPower K n y x : ℂ)*v y‖ : ℂ)*S at hp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hn y x),Complex.ofReal_mul] at hp
  have hc : (realKernelPower K n y x : ℂ)≠0 := by exact_mod_cast (hn y x).ne'
  have hph : (‖S‖ : ℂ)*v y=(‖v y‖ : ℂ)*S := by
    apply mul_left_cancel₀ hc
    calc
      (realKernelPower K n y x : ℂ)*((‖S‖ : ℂ)*v y)=
        (‖S‖ : ℂ)*((realKernelPower K n y x : ℂ)*v y) := by ring
      _ = ((realKernelPower K n y x : ℂ)*(‖v y‖ : ℂ))*S := hp
      _ = (realKernelPower K n y x : ℂ)*((‖v y‖ : ℂ)*S) := by ring
  have hSexp : S=(‖S‖ : ℂ)*Complex.exp (Complex.arg S*Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I S).symm
  have hS0 : (‖S‖ : ℂ)≠0 := by exact_mod_cast hSpos.ne'
  apply mul_left_cancel₀ hS0
  rw [hph]
  conv_lhs => rw [hSexp]
  ring

omit [DecidableEq E] in
/-- ch-markov.tex:3753–3755. From `v=e^{iα}|v|` and `|v|P=|v|` one gets
`vP=v`; together with `vP=e^{iθ}v`, `v≠0`, this gives `e^{iθ}=1`. -/
theorem source_peripheral_phase_conclusion (K : E → E → ℝ)
    (v : E → ℂ) (hne : v≠0) (ζ : ℂ) (hv : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x)
    (α : ℝ) (hα : ∀ y,v y=Complex.exp (α*Complex.I)*(‖v y‖ : ℂ))
    (habs : ∀ x,(∑ y,K y x*‖v y‖)=‖v x‖) :
    (∀ x,(∑ y,(K y x : ℂ)*v y)=v x) ∧ ζ=1 := by
  have hfix (x : E) : (∑ y,(K y x : ℂ)*v y)=v x := by
    calc
      (∑ y,(K y x : ℂ)*v y)=Complex.exp (α*Complex.I)*((∑ y,K y x*‖v y‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        nth_rewrite 1 [hα y]
        push_cast
        ring
      _ = v x := by rw [habs x,← hα x]
  refine ⟨hfix,?_⟩
  obtain ⟨x,hx⟩ : ∃ x,v x≠0 := by
    by_contra! hh
    exact hne (funext hh)
  have h := (hv x).symm.trans (hfix x)
  exact mul_right_cancel₀ hx (by rw [one_mul]; exact h)

/-- ch-markov.tex:3742, implication (b)⇒(c), assembled from the printed
steps: every modulus-one eigenvalue equals `1`. -/
theorem source_spectrum_eventual_positivity_implies_peripheral_one (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hb : ∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y) :
    ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖=1 → ζ=1 := by
  intro ζ hζ hunit
  obtain ⟨r,hr⟩ := hb
  have hθ : Complex.exp ((Complex.arg ζ : ℝ)*Complex.I)=ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hunit,Complex.ofReal_one,one_mul] at this
  rw [← hθ] at hζ hunit ⊢
  obtain ⟨_,v,hne,hv,_⟩ := source_peripheral_left_eigenvector K _ hζ
  obtain ⟨α,hα⟩ := source_peripheral_common_phase K hK hrow v hne _ hunit hv r (hr r le_rfl)
  have habs := (source_peripheral_absolute_equality K hK hrow v _ hunit hv 1).1
  have h1 : ∀ x y,realKernelPower K 1 x y=K x y := by
    intro x y
    simp [realKernelPower,realKernelComp,ite_mul,tsum_fintype]
  simp only [h1] at habs
  exact (source_peripheral_phase_conclusion K v hne _ hv α hα habs).2

end ProSto.Markov
