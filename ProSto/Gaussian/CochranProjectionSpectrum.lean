import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The spectrum of a symmetric idempotent in the Cochran argument

Source: `ch-gaussiennes.tex:338–342`. The diagonalization of an orthogonal
projection has only the entries zero and one. This file isolates that fact
through Mathlib's orthonormal eigenbasis for symmetric operators.
-/

namespace ProSto.Gaussian

open scoped BigOperators

/-- Every eigenvalue in Mathlib's ordered eigenbasis of a symmetric idempotent
is zero or one. This is the algebraic spectral step behind the source's
diagonal matrix `diag(1,…,1,0,…,0)`. -/
theorem cochran_symmetric_idempotent_eigenvalue_eq_zero_or_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (hIdempotent : T.comp T = T)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    hT.eigenvalues hn i = 0 ∨ hT.eigenvalues hn i = 1 := by
  let eval := hT.eigenvalues hn i
  let b := hT.eigenvectorBasis hn
  have heigen : T (b i) = eval • b i := by
    simp [eval, b]
  have hidem := congrArg (fun S : E →ₗ[ℝ] E => S (b i)) hIdempotent
  change T (T (b i)) = T (b i) at hidem
  rw [heigen, map_smul, heigen] at hidem
  have hscalar : (eval ^ 2 - eval) • b i = 0 := by
    calc
      (eval ^ 2 - eval) • b i = (eval ^ 2) • b i - eval • b i := by rw [sub_smul]
      _ = eval • (eval • b i) - eval • b i := by rw [pow_two, smul_smul]
      _ = 0 := sub_eq_zero.mpr hidem
  have hnorm := congrArg norm hscalar
  have hunit : ‖b i‖ = 1 := b.orthonormal.1 i
  rw [norm_smul, Real.norm_eq_abs, hunit] at hnorm
  have hnorm' : |eval ^ 2 - eval| = 0 := by simpa using hnorm
  have hpoly : eval ^ 2 - eval = 0 := abs_eq_zero.mp hnorm'
  have hFactors : eval = 0 ∨ eval = 1 := by
    rcases mul_eq_zero.mp (by nlinarith [hpoly] : eval * (eval - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  simpa [eval] using hFactors

/-- The number of ones in the ordered eigenvalue list equals the dimension of
the projection range. This identifies the block size `d` in the source's
diagonal form with the rank of the orthogonal projection. -/
theorem cochran_symmetric_idempotent_one_eigenvalue_count
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (hIdempotent : T.comp T = T)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    (Finset.univ.filter fun i : Fin n => hT.eigenvalues hn i = 1).card =
      Module.finrank ℝ (LinearMap.range T) := by
  have hRangeEigen : LinearMap.range T = Module.End.eigenspace T 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨y, rfl⟩
      change T (T y) = (1 : ℝ) • T y
      rw [← LinearMap.comp_apply, hIdempotent]
      simp
    · intro hx
      refine ⟨x, ?_⟩
      simpa using hx
  calc
    (Finset.univ.filter fun i : Fin n => hT.eigenvalues hn i = 1).card =
        Module.finrank ℝ (Module.End.eigenspace T 1) := by
          simpa using hT.card_filter_eigenvalues_eq hn (1 : ℝ)
    _ = Module.finrank ℝ (LinearMap.range T) := by rw [← hRangeEigen]

/-- In the ordered eigenbasis, the eigenvalues of a symmetric idempotent are
one exactly on the prefix whose length is the dimension of its range. This is
the dimension/rank identification needed for the source's diagonal `D`. -/
theorem cochran_symmetric_idempotent_eigenvalue_eq_one_iff_lt_rank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (hIdempotent : T.comp T = T)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    hT.eigenvalues hn i = 1 ↔ i.val < Module.finrank ℝ (LinearMap.range T) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j => hT.eigenvalues hn j = 1
  let d : ℕ := Module.finrank ℝ (LinearMap.range T)
  have hcount : S.card = d := by
    simpa [S, d] using cochran_symmetric_idempotent_one_eigenvalue_count T hT hIdempotent hn
  have hanti : Antitone (hT.eigenvalues hn) := hT.eigenvalues_antitone hn
  have htwo (j : Fin n) : hT.eigenvalues hn j = 0 ∨ hT.eigenvalues hn j = 1 :=
    cochran_symmetric_idempotent_eigenvalue_eq_zero_or_one T hT hIdempotent hn j
  constructor
  · intro hi
    have hsubset : Finset.Iic i ⊆ S := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      rcases htwo j with hz | ho
      · have hji := hanti hj
        rw [hi, hz] at hji
        norm_num at hji
      · exact ho
    have hcard : i.val + 1 ≤ d := by
      have := Finset.card_le_card hsubset
      simpa [hcount] using this
    exact Nat.lt_of_succ_le hcard
  · intro hi
    by_contra hne
    have hz : hT.eigenvalues hn i = 0 := by
      rcases htwo i with hz | ho
      · exact hz
      · exact (hne ho).elim
    have hsubset : S ⊆ Finset.Iio i := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hnot
      have hij : i ≤ j := le_of_not_gt hnot
      have hle := hanti hij
      rw [hz] at hle
      rw [hj] at hle
      norm_num at hle
    have hcard : d ≤ i.val := by
      have := Finset.card_le_card hsubset
      simpa [hcount] using this
    exact (not_lt_of_ge hcard hi)

end ProSto.Gaussian
