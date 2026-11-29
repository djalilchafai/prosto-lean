import ProSto.Markov.FiniteSourcePerronAbsoluteWeight
import ProSto.Markov.FiniteComplexTrianglePhase

/-! Source spectral clause (iii), (b)⇒(c). An actual positive power forces
all components of a peripheral left eigenvector to have the same phase. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finiteSource_positive_power_peripheral_one (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (r : ℕ) (hr : ∀ x y,0<realKernelPower K r x y)
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) (hunit : ‖ζ‖=1) : ζ=1 := by
  obtain ⟨v,hne,hv⟩ := finiteSourceSpectrum_left_eigenvector K ζ hζ
  have ha := finiteSourcePerron_absolute_invariant K hK hrow v ζ hunit hv
  have hvn := finiteSource_left_eigenvector_power K v ζ hv r
  have hpow : ‖ζ^r‖=1 := by simp [norm_pow,hunit]
  have han := finiteSourcePerron_absolute_invariant (realKernelPower K r)
    (fun x y => (hr x y).le) (finiteSource_realKernelPower_row_sum K hrow r) v (ζ^r) hpow hvn
  obtain ⟨x,hx⟩ : ∃ x,v x≠0 := by
    by_contra! hh
    exact hne (funext hh)
  let S : ℂ := ∑ y,(realKernelPower K r y x : ℂ)*v y
  have hSnorm : ‖S‖=‖v x‖ := by dsimp [S]; rw [hvn x,norm_mul,hpow,one_mul]
  have hSpos : 0<‖S‖ := hSnorm.symm ▸ norm_pos_iff.mpr hx
  have heq : ‖∑ y,(realKernelPower K r y x : ℂ)*v y‖=
      ∑ y,‖(realKernelPower K r y x : ℂ)*v y‖ := by
    rw [hSnorm]
    symm
    calc
      (∑ y,‖(realKernelPower K r y x : ℂ)*v y‖)=∑ y,realKernelPower K r y x*‖v y‖ := by
        apply Finset.sum_congr rfl
        intro y _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr y x)]
      _ = ‖v x‖ := han x
  have hphase (y : E) : (‖S‖ : ℂ)*v y=(‖v y‖ : ℂ)*S := by
    have hp := finiteComplex_triangle_phase (fun y => (realKernelPower K r y x : ℂ)*v y) heq y
    change (‖S‖ : ℂ)*((realKernelPower K r y x : ℂ)*v y)=
      (‖(realKernelPower K r y x : ℂ)*v y‖ : ℂ)*S at hp
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr y x),Complex.ofReal_mul] at hp
    apply mul_left_cancel₀ (show (realKernelPower K r y x : ℂ)≠0 by exact_mod_cast (hr y x).ne')
    calc
      (realKernelPower K r y x : ℂ)*((‖S‖ : ℂ)*v y)=
        (‖S‖ : ℂ)*((realKernelPower K r y x : ℂ)*v y) := by ring
      _ = ((realKernelPower K r y x : ℂ)*(‖v y‖ : ℂ))*S := hp
      _ = (realKernelPower K r y x : ℂ)*((‖v y‖ : ℂ)*S) := by ring
  have hfixed : (‖S‖ : ℂ)*(ζ*v x)=(‖S‖ : ℂ)*v x := by
    calc
      (‖S‖ : ℂ)*(ζ*v x)=(‖S‖ : ℂ)*(∑ y,(K y x : ℂ)*v y) := by rw [hv x]
      _ = ∑ y,(K y x : ℂ)*((‖S‖ : ℂ)*v y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ y,(K y x : ℂ)*((‖v y‖ : ℂ)*S) := by simp_rw [hphase]
      _ = (∑ y,(K y x : ℂ)*(‖v y‖ : ℂ))*S := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = (‖v x‖ : ℂ)*S := by
        have hh := congrArg (fun t : ℝ => (t : ℂ)) (ha x)
        simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using congrArg (fun t : ℂ => t*S) hh
      _ = (‖S‖ : ℂ)*v x := (hphase x).symm
  have hc : (‖S‖ : ℂ)≠0 := by exact_mod_cast hSpos.ne'
  have hh := mul_left_cancel₀ hc hfixed
  exact mul_right_cancel₀ hx (by simpa only [one_mul] using hh : ζ*v x=1*v x)

end ProSto.Markov
