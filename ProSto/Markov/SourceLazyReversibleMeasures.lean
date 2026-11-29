import ProSto.Markov.SourceLazyKernelPerturbation
import ProSto.Markov.SourceReversibleFiniteWordCriterion

/-! The archived assertion about the reversible measures of a lazy kernel. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem lazy_kernel_reversible_measures (K : E → E → ℝ) (nonneg : ∀ x y,0≤K x y)
    (rows : ∀ x,∑' y,K x y=1) (p : ℝ) (hp : 0≤p) (hp' : p<1) :
    let L := lazyRowKernel K (fun _ => p)
    (∀ x y,0≤L x y) ∧ (∀ x,∑' y,L x y=1) ∧
    ∀ μ : Measure E, SourceReversibleMeasure (realKernelENN L) μ ↔
      SourceReversibleMeasure (realKernelENN K) μ := by
  intro L
  obtain ⟨nn,stoch,_,_⟩ := lazy_row_kernel_stochastic_irreducible K nonneg rows _ (fun _ => ⟨hp,hp'⟩)
  refine ⟨nn,stoch,fun μ => ?_⟩
  let a := ENNReal.ofReal (1-p)
  have pos : 0<a := ENNReal.ofReal_pos.mpr (sub_pos.mpr hp')
  have entry (x y : E) (hne : x≠y) :
      μ {x} * realKernelENN L x y = a * (μ {x} * realKernelENN K x y) := by
    simp [L,lazyRowKernel,hne,realKernelENN,a,ENNReal.ofReal_mul (sub_nonneg.mpr hp'.le),mul_left_comm]
  have pair (x y : E) :
      μ {x} * realKernelENN L x y = μ {y} * realKernelENN L y x ↔
      μ {x} * realKernelENN K x y = μ {y} * realKernelENN K y x := by
    by_cases eq : x=y
    · subst y; simp
    · rw [entry x y eq,entry y x (Ne.symm eq)]
      exact ENNReal.mul_right_inj pos.ne' ENNReal.ofReal_ne_top
  exact ⟨fun h => ⟨h.1,h.2.1,fun x y => (pair x y).mp (h.2.2 x y)⟩,
    fun h => ⟨h.1,h.2.1,fun x y => (pair x y).mpr (h.2.2 x y)⟩⟩
end ProSto.Markov
