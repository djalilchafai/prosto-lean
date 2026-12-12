import ProSto.Markov.FiniteMarkovLiouville
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Dynamics.PeriodicPts.Defs

/-! Remarks following the theorem “Spectre et période”,
ch-markov.tex:3719–3723.
* For an irreducible stochastic matrix on a finite set, `1` is a simple
  eigenvalue: its eigenspace is the line of constants (geometric
  simplicity), the maximal generalized eigenspace equals it, and the root
  multiplicity of `1` in the characteristic polynomial is `1` (algebraic
  simplicity).
* The spectrum of a permutation matrix is the union, over the cycles of the
  permutation, of the roots of unity of order dividing the cycle length
  (the cycle through `x` has length `Function.minimalPeriod σ x`). -/
open Classical Polynomial
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Complex harmonic vectors of an irreducible finite stochastic matrix are
constant (real and imaginary parts, by the real Liouville theorem). -/
theorem source_complex_harmonic_constant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (v : E → ℂ)
    (hv : ∀ x,(∑ y,(K x y : ℂ)*v y)=v x) : ∃ c : ℂ,∀ x,v x=c := by
  have hre : finiteMarkovOperator K (fun x => (v x).re)=(fun x => (v x).re) := by
    ext x
    rw [finiteMarkovOperator_apply]
    have hh := congrArg Complex.re (hv x)
    rw [Complex.re_sum] at hh
    simpa only [Complex.re_ofReal_mul] using hh
  have him : finiteMarkovOperator K (fun x => (v x).im)=(fun x => (v x).im) := by
    ext x
    rw [finiteMarkovOperator_apply]
    have hh := congrArg Complex.im (hv x)
    rw [Complex.im_sum] at hh
    simpa only [Complex.im_ofReal_mul] using hh
  obtain ⟨a,ha⟩ := finiteMarkov_harmonic_constant K hK hrow hirr z _ hre
  obtain ⟨b,hb⟩ := finiteMarkov_harmonic_constant K hK hrow hirr z _ him
  exact ⟨⟨a,b⟩,fun x => Complex.ext (ha x) (hb x)⟩

/-- A real invariant probability row vector, obtained from the Perron
absolute value of a left eigenvector for the eigenvalue `1`. -/
theorem source_left_invariant_probability_vector (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1) (z : E) :
    ∃ p : E → ℝ,(∀ x,0≤p x) ∧ (∑ x,p x)=1 ∧ ∀ x,(∑ y,K y x*p y)=p x := by
  obtain ⟨u,hne,hu⟩ := finiteSourceSpectrum_left_eigenvector K 1 (finiteSourceSpectrum_one K hrow z)
  have ha := finiteSourcePerron_absolute_invariant K hK hrow u 1 (by simp) hu
  obtain ⟨w,hw⟩ : ∃ w,u w≠0 := by
    by_contra! hh
    exact hne (funext hh)
  let T := ∑ x,‖u x‖
  have hT : 0<T := lt_of_lt_of_le (norm_pos_iff.mpr hw)
    (Finset.single_le_sum (f := fun x => ‖u x‖) (fun x _ => norm_nonneg _) (Finset.mem_univ w))
  refine ⟨fun x => ‖u x‖/T,fun x => div_nonneg (norm_nonneg _) hT.le,?_,?_⟩
  · rw [← Finset.sum_div]
    exact div_self hT.ne'
  · intro x
    show (∑ y,K y x*(‖u y‖/T))=‖u x‖/T
    rw [← ha x,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    ring

/-- ch-markov.tex:3719–3720. `1` is a simple eigenvalue of the actual
irreducible stochastic matrix: geometric simplicity (eigenspace = constants,
dimension one), no generalized eigenvectors beyond it, and algebraic
simplicity (root multiplicity one in the characteristic polynomial). -/
theorem source_eigenvalue_one_simple (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    let φ : Module.End ℂ (E → ℂ) := Matrix.toLin' (finiteSourceComplexMatrix K)
    Module.End.eigenspace φ 1=Submodule.span ℂ {fun _ => (1 : ℂ)} ∧
    Module.finrank ℂ (Module.End.eigenspace φ 1)=1 ∧
    Module.End.maxGenEigenspace φ 1=Module.End.eigenspace φ 1 ∧
    (finiteSourceComplexMatrix K).charpoly.rootMultiplicity 1=1 := by
  intro φ
  have happ (v : E → ℂ) (x : E) : φ v x=∑ y,(K x y : ℂ)*v y := by
    simp [φ,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,finiteSourceComplexMatrix]
  -- eigenspace = constants
  have heig : Module.End.eigenspace φ 1=Submodule.span ℂ {fun _ => (1 : ℂ)} := by
    ext v
    rw [Module.End.mem_eigenspace_iff,Submodule.mem_span_singleton,one_smul]
    constructor
    · intro hv
      obtain ⟨c,hc⟩ := source_complex_harmonic_constant K hK hrow hirr z v
        (fun x => by rw [← happ]; exact congrFun hv x)
      exact ⟨c,by ext x; simp [hc x]⟩
    · rintro ⟨c,rfl⟩
      ext x
      rw [happ]
      have hr := hrow x
      rw [tsum_fintype] at hr
      simp only [Pi.smul_apply,smul_eq_mul,mul_one]
      rw [← Finset.sum_mul]
      have : (∑ y,(K x y : ℂ))=1 := by exact_mod_cast hr
      rw [this,one_mul]
  have hne : (fun _ => (1 : ℂ) : E → ℂ)≠0 := by
    intro h
    have := congrFun h z
    simp at this
  have hfin : Module.finrank ℂ (Module.End.eigenspace φ 1)=1 := by
    rw [heig]
    exact finrank_span_singleton hne
  -- no Jordan block: a mean-zero argument with an invariant probability
  obtain ⟨p,hp0,hp1,hpinv⟩ := source_left_invariant_probability_vector K hK hrow z
  let ψ : Module.End ℂ (E → ℂ) := φ-(1 : ℂ)•(1 : Module.End ℂ (E → ℂ))
  have hψ (w : E → ℂ) (x : E) : ψ w x=(∑ y,(K x y : ℂ)*w y)-w x := by
    simp [ψ,happ]
  have hkill (w : E → ℂ) (h : ψ (ψ w)=0) : ψ w=0 := by
    obtain ⟨c,hc⟩ := source_complex_harmonic_constant K hK hrow hirr z (ψ w) (by
      intro x
      have hx := congrFun h x
      rw [hψ] at hx
      exact sub_eq_zero.mp hx)
    have hmean : (∑ x,(p x : ℂ)*ψ w x)=0 := by
      simp_rw [hψ,mul_sub,Finset.mul_sum]
      rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_eq_zero]
      apply Finset.sum_congr rfl
      intro y _
      have hh : (∑ x,(p x : ℂ)*((K x y : ℂ)*w y))=((∑ x,K x y*p x : ℝ) : ℂ)*w y := by
        rw [Complex.ofReal_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        push_cast
        ring
      rw [hh,hpinv y]
    have hc0 : c=0 := by
      have : (∑ x,(p x : ℂ)*ψ w x)=c := by
        simp_rw [hc,← Finset.sum_mul]
        have : (∑ x,(p x : ℂ))=1 := by exact_mod_cast hp1
        rw [this,one_mul]
      rw [← this,hmean]
    ext x
    rw [hc x,hc0]
    rfl
  have hpow : ∀ k (w : E → ℂ),(ψ^k) w=0 → ψ w=0 := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp only [pow_zero,one_apply_eq_self] at hw
      rw [hw,map_zero]
    | succ k ih =>
      intro w hw
      rw [pow_succ,mul_apply_eq_comp] at hw
      exact hkill w (ih (ψ w) hw)
  have hmax : Module.End.maxGenEigenspace φ 1=Module.End.eigenspace φ 1 := by
    apply le_antisymm
    · intro w hw
      rw [Module.End.mem_maxGenEigenspace] at hw
      obtain ⟨k,hk⟩ := hw
      rw [Module.End.mem_eigenspace_iff]
      have := hpow k w hk
      have hx := sub_eq_zero.mp (show φ w-(1 : ℂ)•w=0 by simpa [ψ] using this)
      exact hx
    · intro w hw
      rw [Module.End.mem_eigenspace_iff] at hw
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1,by simp [hw]⟩
  refine ⟨heig,hfin,hmax,?_⟩
  rw [← Matrix.charpoly_toLin',← LinearMap.finrank_maxGenEigenspace_eq,hmax,hfin]

/-- The eigenvector of a permutation matrix attached to a cycle and a root
of unity whose order divides the cycle length. -/
def sourcePermCycleVector (σ : Equiv.Perm E) (x : E) (ζ : ℂ) (y : E) : ℂ :=
  ∑ k ∈ Finset.range (Function.minimalPeriod σ x),if (σ^[k]) x=y then ζ^(k+1) else 0

/-- ch-markov.tex:3722–3723. The spectrum of a permutation matrix is the
union over the cycles of the permutation (the cycle through `x` has length
`minimalPeriod σ x`) of the roots of unity of order dividing that length. -/
theorem source_permMatrix_spectrum (σ : Equiv.Perm E) :
    spectrum ℂ (σ.permMatrix ℂ)={ζ | ∃ x,ζ^(Function.minimalPeriod σ x)=1} := by
  have hper (x : E) : 0<Function.minimalPeriod σ x := by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    have h := pow_orderOf_eq_one σ
    change (σ^[orderOf σ]) x=x
    rw [← Equiv.Perm.coe_pow,h]
    rfl
  ext ζ
  simp only [Set.mem_ofPred_eq]
  rw [← Matrix.spectrum_mulVecLin,← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv,hne⟩ := h.exists_hasEigenvector
    have hv' : v ∘ σ=ζ • v := by
      rw [← Matrix.permMatrix_mulVec,← Matrix.mulVecLin_apply]
      exact Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨x,hx⟩ : ∃ x,v x≠0 := by
      by_contra! hh
      exact hne (funext hh)
    have hit : ∀ k,v ((σ^[k]) x)=ζ^k*v x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply',pow_succ]
        have := congrFun hv' ((σ^[k]) x)
        simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at this
        rw [this,ih]
        ring
    refine ⟨x,?_⟩
    have h1 := hit (Function.minimalPeriod σ x)
    rw [Function.iterate_minimalPeriod] at h1
    have : (1 : ℂ)*v x=ζ^(Function.minimalPeriod σ x)*v x := by rw [one_mul]; exact h1
    exact (mul_right_cancel₀ hx this).symm
  · rintro ⟨x,hζ⟩
    set m := Function.minimalPeriod σ x with hm
    have hm0 := hper x
    let v := sourcePermCycleVector σ x ζ
    have hvx : v x=ζ := by
      dsimp [v,sourcePermCycleVector]
      rw [← hm,Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        have hlt : k < m := Finset.mem_range.mp hk
        have hne : (σ^[k]) x≠x := fun he =>
          Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk0 hlt he
        simp [hne]
      · intro h
        exact absurd (Finset.mem_range.mpr hm0) h
    have hζ0 : ζ≠0 := by
      intro h
      rw [h,zero_pow hm0.ne'] at hζ
      exact zero_ne_one hζ
    have hvσ : ∀ y,v (σ y)=ζ*v y := by
      intro y
      obtain ⟨n,hn⟩ : ∃ n,m=n+1 := ⟨m-1,by omega⟩
      dsimp [v,sourcePermCycleVector]
      rw [← hm,hn,Finset.sum_range_succ',Finset.sum_range_succ,mul_add,Finset.mul_sum]
      have hfix : (σ^[n+1]) x=x := by rw [← hn]; exact Function.iterate_minimalPeriod
      have hwrap : (x=σ y) ↔ (σ^[n]) x=y := by
        constructor
        · intro h
          apply σ.injective
          rw [← h,← Function.iterate_succ_apply' σ n x,hfix]
        · intro h
          rw [← h,← Function.iterate_succ_apply' σ n x,hfix]
      have hζn : ζ^(n+1)=1 := by rw [← hn]; exact hζ
      have hfst : ∀ k,((σ^[k+1]) x=σ y) ↔ (σ^[k]) x=y := by
        intro k
        rw [Function.iterate_succ_apply']
        exact σ.injective.eq_iff
      have hsum : (∑ k ∈ Finset.range n,if (σ^[k+1]) x=σ y then ζ^(k+1+1) else 0)=
          ∑ k ∈ Finset.range n,ζ*(if (σ^[k]) x=y then ζ^(k+1) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : (σ^[k]) x=y
        · rw [ite_eq_left ((hfst k).mpr hk),ite_eq_left hk]
          ring
        · rw [ite_eq_right (fun h => hk ((hfst k).mp h)),ite_eq_right hk,mul_zero]
      rw [hsum]
      congr 1
      simp only [Function.iterate_zero,id_eq,zero_add,pow_one]
      by_cases hy : (σ^[n]) x=y
      · rw [ite_eq_left (hwrap.mpr hy),ite_eq_left hy,hζn,mul_one]
      · rw [ite_eq_right (fun h => hy (hwrap.mp h)),ite_eq_right hy,mul_zero]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · rw [Matrix.mulVecLin_apply,Matrix.permMatrix_mulVec]
      ext y
      simp [hvσ y]
    · intro h
      have := congrFun h x
      rw [hvx] at this
      exact hζ0 this

end ProSto.Markov
