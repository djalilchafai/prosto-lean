import ProSto.Markov.FiniteMarkovInvariantMean

/-! The printed finite Poisson argument: constants form the one-dimensional
harmonic kernel; rank-nullity identifies the generator range with the
codimension-one mean-zero space. Uniqueness is modulo an additive constant. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteMarkovGenerator_constant (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (c : ℝ) : finiteMarkovGenerator K (fun _ => c)=0 := by
  ext x
  change (∑ y,K x y*c)-c=0
  rw [← Finset.sum_mul]
  have hh : (∑ y,K x y)=1 := by simpa only [tsum_fintype] using hrow x
  rw [hh,one_mul,sub_self]

theorem finiteMarkovGenerator_kernel (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    LinearMap.ker (finiteMarkovGenerator K)=Submodule.span ℝ {(fun _ : E => (1 : ℝ))} := by
  apply le_antisymm
  · intro g hg
    have hh : finiteMarkovOperator K g=g := by
      have ht := LinearMap.mem_ker.mp hg
      change finiteMarkovOperator K g-g=0 at ht
      exact sub_eq_zero.mp ht
    obtain ⟨c,hc⟩ := finiteMarkov_harmonic_constant K hK hrow hirr z g hh
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    ext x
    simpa using (hc x).symm
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact LinearMap.mem_ker.mpr (finiteMarkovGenerator_constant K hrow 1)

theorem finiteMarkovGenerator_range (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    LinearMap.range (finiteMarkovGenerator K)=LinearMap.ker (finiteMarkovMean μ) := by
  have hle : LinearMap.range (finiteMarkovGenerator K)≤LinearMap.ker (finiteMarkovMean μ) := by
    rintro f ⟨g,rfl⟩
    exact LinearMap.mem_ker.mpr (finiteMarkovMean_generator K hK μ hμ hInv g)
  have hker : Module.finrank ℝ (LinearMap.ker (finiteMarkovGenerator K))=1 := by
    rw [finiteMarkovGenerator_kernel K hK hrow hirr z]
    apply finrank_span_singleton
    intro hh
    have ht := congrFun hh z
    norm_num at ht
  have hsurj : Function.Surjective (finiteMarkovMean μ) := by
    intro c
    exact ⟨fun _ => c,finiteMarkovMean_const μ hμ c⟩
  have hmeanrange : Module.finrank ℝ (LinearMap.range (finiteMarkovMean μ))=1 := by
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top]
    exact Module.finrank_self ℝ
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hL := LinearMap.finrank_range_add_finrank_ker (finiteMarkovGenerator K)
  have hm := LinearMap.finrank_range_add_finrank_ker (finiteMarkovMean μ)
  omega

theorem finiteMarkov_poisson_iff_mean_zero (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f : E → ℝ) :
    finiteMarkovMean μ f=0 ↔ ∃ g,finiteMarkovGenerator K g=f := by
  rw [← LinearMap.mem_ker,← finiteMarkovGenerator_range K hK hrow hirr z μ hμ hInv]
  rfl

theorem finiteMarkov_poisson_unique_mod_constant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (g g' : E → ℝ)
    (hg : finiteMarkovGenerator K g=finiteMarkovGenerator K g') :
    ∃ c : ℝ,∀ x,g x=g' x+c := by
  have hh : finiteMarkovOperator K (g-g')=g-g' := by
    have hz : finiteMarkovGenerator K (g-g')=0 := by rw [map_sub,hg,sub_self]
    change finiteMarkovOperator K (g-g')-(g-g')=0 at hz
    exact sub_eq_zero.mp hz
  obtain ⟨c,hc⟩ := finiteMarkov_harmonic_constant K hK hrow hirr z (g-g') hh
  refine ⟨c,fun x => ?_⟩
  have ht := hc x
  change g x-g' x=c at ht
  linarith

theorem finiteMarkov_centered_poisson_exists (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f : E → ℝ) :
    ∃ g,finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f) := by
  apply (finiteMarkov_poisson_iff_mean_zero K hK hrow hirr z μ hμ hInv _).mp
  change finiteMarkovMean μ (f-(fun _ => finiteMarkovMean μ f))=0
  rw [map_sub,finiteMarkovMean_const μ hμ,sub_self]

end ProSto.Markov
