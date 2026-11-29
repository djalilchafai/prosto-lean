import ProSto.Markov.FiniteSourceSpectrumBasics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The printed Perron argument: absolute values of a unit-modulus left
eigenvector are invariant, since their nonnegative residual has sum zero. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finiteSourceSpectrum_left_eigenvector (K : E → E → ℝ) (ζ : ℂ)
    (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) :
    ∃ v : E → ℂ,v≠0 ∧ ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x := by
  have ht : ζ∈spectrum ℂ (finiteSourceComplexMatrix (fun x y => K y x)) := by
    change ζ∈spectrum ℂ (finiteSourceComplexMatrix K).transpose
    rwa [Matrix.spectrum_transpose]
  exact finiteSourceSpectrum_eigenvector _ ζ ht

theorem finiteSourcePerron_absolute_invariant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (v : E → ℂ) (ζ : ℂ) (hζ : ‖ζ‖=1)
    (hv : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x) :
    ∀ x,(∑ y,K y x*‖v y‖)=‖v x‖ := by
  have hle (x : E) : ‖v x‖≤∑ y,K y x*‖v y‖ := by
    calc
      ‖v x‖=‖∑ y,(K y x : ℂ)*v y‖ := by rw [hv x,norm_mul,hζ,one_mul]
      _ ≤ ∑ y,‖(K y x : ℂ)*v y‖ := norm_sum_le _ _
      _ = ∑ y,K y x*‖v y‖ := by
        apply Finset.sum_congr rfl
        intro y _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK y x)]
  have hsum : (∑ x,‖v x‖)=∑ x,∑ y,K y x*‖v y‖ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    have hr : (∑ x,K y x)=1 := by simpa only [tsum_fintype] using hrow y
    rw [hr,one_mul]
  have hh := (Finset.sum_eq_sum_iff_of_le (fun x (_ : x∈Finset.univ) => hle x)).mp hsum
  exact fun x => (hh x (Finset.mem_univ x)).symm

theorem finiteSource_left_eigenvector_power (K : E → E → ℝ)
    (v : E → ℂ) (ζ : ℂ) (hv : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x) :
    ∀ n x,(∑ y,(realKernelPower K n y x : ℂ)*v y)=ζ^n*v x := by
  intro n
  induction n with
  | zero => intro x; simp [realKernelPower,apply_ite]
  | succ n ih =>
    intro x
    simp only [realKernelPower,realKernelComp,tsum_fintype,Complex.ofReal_sum,Complex.ofReal_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      (∑ w,∑ y,((realKernelPower K n y w : ℂ)*(K w x : ℂ))*v y)=
          ∑ w,(K w x : ℂ)*(∑ y,(realKernelPower K n y w : ℂ)*v y) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ w,(K w x : ℂ)*(ζ^n*v w) := by simp_rw [ih]
      _ = ζ^n*(∑ w,(K w x : ℂ)*v w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = ζ^(n+1)*v x := by rw [hv x,pow_succ]; ring

theorem finiteSource_realKernelPower_row_sum (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (n : ℕ) (x : E) :
    (∑' y,realKernelPower K n x y)=1 := by
  induction n with
  | zero => simp [realKernelPower]
  | succ n ih =>
    simp only [realKernelPower,realKernelComp,tsum_fintype]
    rw [Finset.sum_comm]
    calc
      (∑ z,∑ y,realKernelPower K n x z*K z y)=
          ∑ z,realKernelPower K n x z*(∑ y,K z y) := by simp_rw [Finset.mul_sum]
      _ = ∑ z,realKernelPower K n x z := by
        have hr (z : E) : (∑ y,K z y)=1 := by simpa only [tsum_fintype] using hrow z
        simp_rw [hr,mul_one]
      _ = 1 := by simpa only [tsum_fintype] using ih

end ProSto.Markov
