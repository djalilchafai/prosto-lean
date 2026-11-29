import ProSto.Brownian.SourceUnitFourierBasis
import ProSto.Brownian.SourceUnitHaarBasis
import ProSto.Brownian.SourceUnitLegendreBasis

/-! The three named Hilbert bases in the pre-Brownian series construction. -/

namespace ProSto.Brownian

/-- On the real Lebesgue unit interval one may take the normalized shifted
Legendre polynomials, the normalized real trigonometric Fourier system, or
the constant function and the normalized dyadic Haar wavelets. -/
theorem source_unit_prebrownian_three_named_bases :
    ∃ legendre fourier haar : HilbertBasis ℕ ℝ SourcePreBrownianHilbert,
      (legendre : ℕ → SourcePreBrownianHilbert) = sourceUnitLegendre ∧
      (fourier : ℕ → SourcePreBrownianHilbert) = sourceUnitFourier ∘ Equiv.intEquivNat.symm ∧
      (haar : ℕ → SourcePreBrownianHilbert) = sourceUnitHaar := by
  obtain ⟨legendre, hLegendre⟩ := source_unit_legendre_hilbert_basis
  obtain ⟨fourier, hFourier⟩ := source_unit_fourier_hilbert_basis
  obtain ⟨haar, hHaar⟩ := source_unit_haar_hilbert_basis
  exact ⟨legendre, fourier, haar, hLegendre, hFourier, hHaar⟩

end ProSto.Brownian
