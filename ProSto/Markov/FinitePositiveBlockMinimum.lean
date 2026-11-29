import ProSto.Markov.FiniteSourceEventualPositivity

/-! The source's actual positive block and minimum transition entry. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finiteSource_positive_block_minimum (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r : ℕ,0<r ∧ ∃ ε : ℝ,0<ε ∧ ε≤1 ∧
      (∀ x y,ε≤realKernelPower K r x y) ∧
      (∃ x y,ε=realKernelPower K r x y) := by
  letI : Nonempty E := ⟨z⟩
  obtain ⟨t,ht⟩ := finiteSource_aperiodic_uniform_eventual K hK hrow hirr z haper
  let r := max t 1
  have hr : ∀ x y,0<realKernelPower K r x y := ht r (le_max_left _ _)
  let ε := Finset.univ.inf' Finset.univ_nonempty (fun p : E×E => realKernelPower K r p.1 p.2)
  have hε : 0<ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun p _ => hr p.1 p.2)
  have hmin (x y : E) : ε≤realKernelPower K r x y := Finset.inf'_le _ (Finset.mem_univ (x,y))
  have hbound : ε≤1 := (hmin z z).trans
    ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 r z z).2
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : E×E => realKernelPower K r p.1 p.2)
  exact ⟨r,by dsimp [r]; omega,ε,hε,hbound,hmin,p.1,p.2,hp⟩

end ProSto.Markov
