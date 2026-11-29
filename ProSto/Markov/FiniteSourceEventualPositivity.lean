import ProSto.Markov.PeriodSourceTheorem

/-! Source spectral clause (iii), (a)⇒(b): finite maxima of the eventual
return/access thresholds from the original period theorem. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finiteSource_aperiodic_uniform_eventual (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y := by
  have hp := sourceKernelPeriod_one_eventual K hK hrow hirr z haper
  choose t ht using hp
  let r := Finset.univ.sup (fun p : E×E => t p.1 p.2)
  refine ⟨r,fun n hn x y => ht x y n ?_⟩
  exact (Finset.le_sup (f := fun p : E×E => t p.1 p.2) (Finset.mem_univ (x,y))).trans hn

end ProSto.Markov
