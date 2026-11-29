import ProSto.Markov.FiniteSourceSpectrumBasics
import Mathlib.Analysis.Matrix.Spectrum

/-! The printed diagonal square-root similarity turns an actually reversible
finite real kernel into a real symmetric matrix with the same spectrum. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

def finiteSourceSymmetrizedKernel (K : E → E → ℝ) (p : E → ℝ) (x y : E) : ℝ :=
  Real.sqrt (p x)*K x y/Real.sqrt (p y)

theorem finiteSourceSymmetrizedKernel_symmetric (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) (hb : ∀ x y,p x*K x y=p y*K y x) :
    ∀ x y,finiteSourceSymmetrizedKernel K p x y=finiteSourceSymmetrizedKernel K p y x := by
  intro x y
  apply (div_eq_div_iff (Real.sqrt_pos.mpr (hp y)).ne' (Real.sqrt_pos.mpr (hp x)).ne').mpr
  calc
    (Real.sqrt (p x)*K x y)*Real.sqrt (p x)=(Real.sqrt (p x))^2*K x y := by ring
    _ = p x*K x y := by rw [Real.sq_sqrt (hp x).le]
    _ = p y*K y x := hb x y
    _ = (Real.sqrt (p y)*K y x)*Real.sqrt (p y) := by
      calc
        p y*K y x=(Real.sqrt (p y))^2*K y x := by rw [Real.sq_sqrt (hp y).le]
        _ = _ := by ring

theorem finiteSourceSymmetrizedKernel_spectrum (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) :
    spectrum ℂ (finiteSourceComplexMatrix (finiteSourceSymmetrizedKernel K p))=
      spectrum ℂ (finiteSourceComplexMatrix K) := by
  let D : Matrix E E ℂ := Matrix.diagonal (fun x => (Real.sqrt (p x) : ℂ))
  let D' : Matrix E E ℂ := Matrix.diagonal (fun x => (Real.sqrt (p x) : ℂ)⁻¹)
  have hn (x : E) : (Real.sqrt (p x) : ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp x)).ne'
  have hh : D*D'=1 := by
    rw [show D*D'=Matrix.diagonal (fun x => (Real.sqrt (p x) : ℂ)*(Real.sqrt (p x) : ℂ)⁻¹) from Matrix.diagonal_mul_diagonal _ _]
    simp only [mul_inv_cancel₀ (hn _)]
    exact Matrix.diagonal_one
  have hh' : D'*D=1 := by
    rw [show D'*D=Matrix.diagonal (fun x => (Real.sqrt (p x) : ℂ)⁻¹*(Real.sqrt (p x) : ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    simp only [inv_mul_cancel₀ (hn _)]
    exact Matrix.diagonal_one
  let u : (Matrix E E ℂ)ˣ := ⟨D,D',hh,hh'⟩
  have he : finiteSourceComplexMatrix (finiteSourceSymmetrizedKernel K p)=
      (u : Matrix E E ℂ)*finiteSourceComplexMatrix K*(↑(u⁻¹) : Matrix E E ℂ) := by
    ext x y
    simp [u,D,D',finiteSourceComplexMatrix,finiteSourceSymmetrizedKernel,
      Matrix.diagonal_mul,Matrix.mul_diagonal,div_eq_mul_inv]
  rw [he,spectrum.units_conjugate]

theorem finiteSource_reversible_positive_spectrum_real (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) (hb : ∀ x y,p x*K x y=p y*K y x)
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) : ζ.im=0 := by
  let L := finiteSourceSymmetrizedKernel K p
  have hsymm := finiteSourceSymmetrizedKernel_symmetric K p hp hb
  have hherm : (finiteSourceComplexMatrix L).IsHermitian := by
    ext x y
    simp [finiteSourceComplexMatrix,Matrix.conjTranspose_apply,hsymm y x,L]
  rw [← finiteSourceSymmetrizedKernel_spectrum K p hp,hherm.spectrum_eq_image_range] at hζ
  rcases hζ with ⟨t,_,rfl⟩
  rfl

end ProSto.Markov
