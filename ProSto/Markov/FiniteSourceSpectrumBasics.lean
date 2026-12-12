import ProSto.Markov.PeriodSourceTheorem
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Complex.Basic

/-! Source finite spectral theorem, clauses (i),(ii): the actual complex
matrix spectrum. The bound follows the printed maximum-coordinate argument. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

def finiteSourceComplexMatrix (K : E → E → ℝ) : Matrix E E ℂ := fun x y => (K x y : ℂ)

theorem finiteSourceSpectrum_eigenvector (K : E → E → ℝ) (ζ : ℂ)
    (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) :
    ∃ v : E → ℂ,v≠0 ∧ ∀ x,(∑ y,(K x y : ℂ)*v y)=ζ*v x := by
  have hh : Module.End.HasEigenvalue (Matrix.toLin' (finiteSourceComplexMatrix K)) ζ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin']
    exact hζ
  obtain ⟨v,hv,hne⟩ := hh.exists_hasEigenvector
  refine ⟨v,hne,fun x => ?_⟩
  exact congrFun (Module.End.mem_eigenspace_iff.mp hv) x

theorem finiteSourceSpectrum_of_eigenvector (K : E → E → ℝ) (ζ : ℂ)
    (v : E → ℂ) (hne : v≠0) (hv : ∀ x,(∑ y,(K x y : ℂ)*v y)=ζ*v x) :
    ζ∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  rw [← Matrix.spectrum_mulVecLin,← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by ext x; exact hv x),hne⟩

theorem finiteSourceSpectrum_norm_le_one (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) : ‖ζ‖≤1 := by
  obtain ⟨v,hne,hv⟩ := finiteSourceSpectrum_eigenvector K ζ hζ
  have hn : Nonempty E := by
    by_contra h
    have : IsEmpty E := not_nonempty_iff.mp h
    exact hne (Subsingleton.elim _ _)
  let := hn
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x => ‖v x‖)
  have hmax : ∀ y,‖v y‖≤‖v x‖ := fun y => hx ▸ Finset.le_sup' (fun y => ‖v y‖) (Finset.mem_univ y)
  have hxpos : 0<‖v x‖ := by
    by_contra hh
    apply hne
    ext y
    have hz : ‖v y‖=0 := le_antisymm ((hmax y).trans (le_of_not_gt hh)) (norm_nonneg _)
    exact norm_eq_zero.mp hz
  have hb : ‖ζ‖*‖v x‖≤1*‖v x‖ := by
    calc
      ‖ζ‖*‖v x‖=‖∑ y,(K x y : ℂ)*v y‖ := by rw [hv x,norm_mul]
      _ ≤ ∑ y,‖(K x y : ℂ)*v y‖ := norm_sum_le _ _
      _ = ∑ y,K x y*‖v y‖ := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK x _)]
      _ ≤ ∑ y,K x y*‖v x‖ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hmax y) (hK x y))
      _ = 1*‖v x‖ := by rw [← Finset.sum_mul]; congr 1; simpa only [tsum_fintype] using hrow x
  exact (mul_le_mul_iff_left₀ hxpos).mp hb

theorem finiteSourceSpectrum_one (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (z : E) :
    (1 : ℂ)∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  apply finiteSourceSpectrum_of_eigenvector K 1 (fun _ => 1)
  · intro h
    have hh := congrFun h z
    simp at hh
  · intro x
    simp only [mul_one]
    have hh : (∑ y,K x y)=1 := by simpa only [tsum_fintype] using hrow x
    exact_mod_cast hh

theorem finiteSourceSpectrum_conjugate (K : E → E → ℝ) (ζ : ℂ)
    (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) :
    starRingEnd ℂ ζ∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  obtain ⟨v,hne,hv⟩ := finiteSourceSpectrum_eigenvector K ζ hζ
  apply finiteSourceSpectrum_of_eigenvector K (starRingEnd ℂ ζ) (fun x => starRingEnd ℂ (v x))
  · intro hh
    apply hne
    ext x
    have ht := congrArg (starRingEnd ℂ) (congrFun hh x)
    simpa using ht
  · intro x
    have hh := congrArg (starRingEnd ℂ) (hv x)
    simpa using hh

end ProSto.Markov
