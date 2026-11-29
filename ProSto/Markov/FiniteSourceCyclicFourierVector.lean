import ProSto.Markov.FiniteSourceSpectrumBasics

/-! The source's finite cyclic Fourier sum of actual successive class laws.
The law and class identities in this algebraic lemma are derived separately
from the original kernel and its periodic classes. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

def finiteSourceCyclicFourierVector (p : ℕ → E → ℝ) (d : ℕ) (ω : ℂ) (x : E) : ℂ :=
  ∑ r ∈ Finset.range d,ω^r*(p r x : ℂ)

theorem finiteSourceCyclicFourierVector_row (K : E → E → ℝ)
    (p : ℕ → E → ℝ) (d : ℕ) (ω : ℂ) (hω : ω^d=1)
    (hcycle : p d=p 0)
    (hstep : ∀ r x,(∑ y,K y x*p r y)=p (r+1) x) :
    ∀ x,ω*(∑ y,(K y x : ℂ)*finiteSourceCyclicFourierVector p d ω y)=
      finiteSourceCyclicFourierVector p d ω x := by
  intro x
  have hshift : (∑ r ∈ Finset.range d,ω^(r+1)*(p (r+1) x : ℂ))=
      ∑ r ∈ Finset.range d,ω^r*(p r x : ℂ) := by
    have hh := Finset.sum_range_succ' (fun r => ω^r*(p r x : ℂ)) d
    simp only [Finset.sum_range_succ,hω,hcycle,pow_zero,one_mul] at hh
    exact add_right_cancel hh.symm
  calc
    ω*(∑ y,(K y x : ℂ)*finiteSourceCyclicFourierVector p d ω y)=
        ∑ r ∈ Finset.range d,ω^(r+1)*((∑ y,K y x*p r y : ℝ) : ℂ) := by
      simp only [finiteSourceCyclicFourierVector,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro y _
      rw [pow_succ]
      ring
    _ = ∑ r ∈ Finset.range d,ω^(r+1)*(p (r+1) x : ℂ) := by simp_rw [hstep]
    _ = finiteSourceCyclicFourierVector p d ω x := hshift

/-- Disjoint class support prevents cancellation: at a state of positive
initial class mass, only the r=0 term survives. -/
theorem finiteSourceCyclicFourierVector_nonzero (p : ℕ → E → ℝ) (d : ℕ) (hd : 0<d)
    (ω : ℂ) (x : E) (hx : p 0 x≠0)
    (hs : ∀ r,0<r → r<d → p r x=0) :
    finiteSourceCyclicFourierVector p d ω≠0 := by
  intro hz
  have hh := congrFun hz x
  change (∑ r ∈ Finset.range d,ω^r*(p r x : ℂ))=0 at hh
  rw [Finset.sum_eq_single 0] at hh
  · apply hx
    simpa using hh
  · intro r hr hn
    simp [hs r (by omega) (Finset.mem_range.mp hr)]
  · intro h
    exact (h (Finset.mem_range.mpr hd)).elim

end ProSto.Markov
