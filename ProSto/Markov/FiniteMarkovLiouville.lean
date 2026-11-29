import ProSto.Markov.FiniteSourcePerronAbsoluteWeight
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Source finite Poisson prelude: the actual transition operator and the
printed maximum principle for harmonic functions, without aperiodicity. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

def finiteMarkovOperator (K : E → E → ℝ) : (E → ℝ) →ₗ[ℝ] (E → ℝ) := Matrix.toLin' K

def finiteMarkovGenerator (K : E → E → ℝ) : (E → ℝ) →ₗ[ℝ] (E → ℝ) :=
  finiteMarkovOperator K-LinearMap.id

theorem finiteMarkovOperator_apply (K : E → E → ℝ) (f : E → ℝ) (x : E) :
    finiteMarkovOperator K f x=∑ y,K x y*f y := rfl

theorem finiteMarkov_harmonic_powers (K : E → E → ℝ) (g : E → ℝ)
    (hg : finiteMarkovOperator K g=g) : ∀ n,finiteMarkovOperator (realKernelPower K n) g=g := by
  intro n
  induction n with
  | zero => ext x; simp [finiteMarkovOperator_apply,realKernelPower,ite_mul]
  | succ n ih =>
    ext x
    change (∑ y,realKernelPower K (n+1) x y*g y)=g x
    simp only [realKernelPower,realKernelComp,tsum_fintype]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      (∑ z,∑ y,(realKernelPower K n x z*K z y)*g y)=
          ∑ z,realKernelPower K n x z*(∑ y,K z y*g y) := by simp_rw [Finset.mul_sum,mul_assoc]
      _ = ∑ z,realKernelPower K n x z*g z := by
        have hh (z : E) : (∑ y,K z y*g y)=g z := congrFun hg z
        simp_rw [hh]
      _ = g x := congrFun ih x

theorem finiteMarkov_harmonic_constant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (g : E → ℝ)
    (hg : finiteMarkovOperator K g=g) : ∃ c : ℝ,∀ x,g x=c := by
  letI : Nonempty E := ⟨z⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hmax (y : E) : g y≤g x := hx ▸ Finset.le_sup' g (Finset.mem_univ y)
  refine ⟨g x,fun y => ?_⟩
  obtain ⟨n,_,hn⟩ := hirr x y
  have hPn (w : E) : 0≤realKernelPower K n x w :=
    ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 n x w).1
  have hh : (∑ w,realKernelPower K n x w*(g x-g w))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    have hr : (∑ w,realKernelPower K n x w)=1 := by
      simpa only [tsum_fintype] using finiteSource_realKernelPower_row_sum K hrow n x
    rw [hr,one_mul]
    have hp : (∑ w,realKernelPower K n x w*g w)=g x := congrFun (finiteMarkov_harmonic_powers K g hg n) x
    rw [hp,sub_self]
  have ht : realKernelPower K n x y*(g x-g y)=0 := by
    apply le_antisymm _ (mul_nonneg (hPn y) (sub_nonneg.mpr (hmax y)))
    rw [← hh]
    exact Finset.single_le_sum (fun w _ => mul_nonneg (hPn w) (sub_nonneg.mpr (hmax w))) (Finset.mem_univ y)
  have hd := (mul_eq_zero.mp ht).resolve_left hn.ne'
  linarith

end ProSto.Markov
