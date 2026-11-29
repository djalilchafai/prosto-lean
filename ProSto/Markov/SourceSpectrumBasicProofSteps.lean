import ProSto.Markov.FiniteSpectrumPeriodFullSourceTheorem

/-! Proof of clause (ii) of the theorem “Spectre et période”,
ch-markov.tex:3728–3734, for the actual finite stochastic matrix `K`
(complexified as `finiteSourceComplexMatrix K`).
* `1` is an eigenvalue with eigenvector `(1,…,1)`;
* for an eigenpair `(λ,v)`, `v≠0`, a coordinate `x` maximizing `|v_x|`
  satisfies `|v_x|=‖v‖_∞>0` and `|λ| ≤ ∑_y K(x,y)|v_y|/|v_x| ≤ 1`.
The statement clauses themselves are the accepted endpoint
`finiteSpectrumPeriod_full_source_theorem`. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- ch-markov.tex:3728–3729. `(1,…,1)` is an eigenvector for the eigenvalue
`1`, hence `1` is in the spectrum. -/
theorem source_spectrum_one_constant_eigenvector (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (z : E) :
    (finiteSourceComplexMatrix K).mulVec (fun _ => (1 : ℂ))=(fun _ => (1 : ℂ)) ∧
    (1 : ℂ)∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  refine ⟨?_,finiteSourceSpectrum_one K hrow z⟩
  ext x
  have hr := hrow x
  rw [tsum_fintype] at hr
  simp only [Matrix.mulVec,dotProduct,finiteSourceComplexMatrix,mul_one]
  exact_mod_cast hr

omit [DecidableEq E] in
/-- ch-markov.tex:3729–3732. The maximum-coordinate argument, literally:
for every eigenpair `K v = λ v` with `v ≠ 0` there is `x` with
`|v_x| = max_y |v_y| > 0` and `|λ| ≤ ∑_y K(x,y)|v_y|/|v_x| ≤ 1`. -/
theorem source_spectrum_eigenvector_max_coordinate (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ζ : ℂ) (v : E → ℂ) (hne : v≠0) (hv : ∀ x,(∑ y,(K x y : ℂ)*v y)=ζ*v x) :
    ∃ x,(∀ y,‖v y‖≤‖v x‖) ∧ 0<‖v x‖ ∧
      ‖ζ‖≤(∑ y,K x y*‖v y‖)/‖v x‖ ∧ (∑ y,K x y*‖v y‖)/‖v x‖≤1 := by
  obtain ⟨w,hw⟩ : ∃ w,v w≠0 := by
    by_contra! hh
    exact hne (funext hh)
  have : Nonempty E := ⟨w⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (fun y => ‖v y‖)
  have hpos : 0<‖v x‖ := lt_of_lt_of_le (norm_pos_iff.mpr hw) (hx w)
  have hr := hrow x
  rw [tsum_fintype] at hr
  have hle : ‖ζ‖*‖v x‖≤∑ y,K x y*‖v y‖ := by
    rw [← norm_mul,← hv x]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro y _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK x y)]
  have hsum : (∑ y,K x y*‖v y‖)≤‖v x‖ := by
    calc
      (∑ y,K x y*‖v y‖)≤∑ y,K x y*‖v x‖ :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hx y) (hK x y))
      _ = ‖v x‖ := by rw [← Finset.sum_mul,hr,one_mul]
  refine ⟨x,hx,hpos,?_,?_⟩
  · rw [le_div_iff₀ hpos]
    exact hle
  · rw [div_le_one hpos]
    exact hsum

/-- ch-markov.tex:3729–3732, assembled: every spectral value of the actual
matrix has a nonzero eigenvector to which the maximum-coordinate bound
applies, hence has modulus at most `1`. -/
theorem source_spectrum_modulus_le_one_by_max_coordinate (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) :
    ∃ v : E → ℂ,v≠0 ∧ (∀ x,(∑ y,(K x y : ℂ)*v y)=ζ*v x) ∧
      ∃ x,(∀ y,‖v y‖≤‖v x‖) ∧ 0<‖v x‖ ∧
        ‖ζ‖≤(∑ y,K x y*‖v y‖)/‖v x‖ ∧ (∑ y,K x y*‖v y‖)/‖v x‖≤1 ∧ ‖ζ‖≤1 := by
  obtain ⟨v,hne,hv⟩ := finiteSourceSpectrum_eigenvector K ζ hζ
  obtain ⟨x,hx,hpos,h1,h2⟩ := source_spectrum_eigenvector_max_coordinate K hK hrow ζ v hne hv
  exact ⟨v,hne,hv,x,hx,hpos,h1,h2,h1.trans h2⟩

/-- ch-markov.tex:3732–3734. Since the matrix is real, the spectrum is
invariant under complex conjugation (both directions). -/
theorem source_spectrum_conjugation_invariant (K : E → E → ℝ) (ζ : ℂ) :
    ζ∈spectrum ℂ (finiteSourceComplexMatrix K) ↔
      starRingEnd ℂ ζ∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  constructor
  · exact finiteSourceSpectrum_conjugate K ζ
  · intro hh
    simpa using finiteSourceSpectrum_conjugate K (starRingEnd ℂ ζ) hh

end ProSto.Markov
