import ProSto.Markov.SourceMetropolisErgodicConsequences
import ProSto.Markov.SourceBoltzmannGibbsLaw

/-! Fixed-temperature Gibbs simulation using energy differences and proposal rows. -/
open Filter MeasureTheory ProSto.Appendices
open scoped Topology
noncomputable section
namespace ProSto.Markov

theorem gibbs_metropolis_energy_simulation {E Ω : Type*} [Countable E] [Nonempty E]
    [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    (V : E → ℝ) (finite : Summable fun x => Real.exp (-V x))
    (R : E → E → ℝ) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (symm : ∀ x y, R x y = 0 ↔ R y x = 0) (irr : RealKernelIrreducible R)
    (aper : ∀ x, sourceKernelPeriod R x = 1) (S : SourceMarkovProcess Ω E)
    (original : S.transition = realKernelENN (mhHastingsEntry (fun x => (gibbsMeasure V).real {x}) R)) :
    (∀ x y, 0 < R x y → mhAcceptance ((gibbsMeasure V).real {x}) ((gibbsMeasure V).real {y})
      (R x y) (R y x) = min 1 (Real.exp (V x-V y) * (R y x / R x y))) ∧
    Tendsto (fun n => sourceTotalVariation (S.measure.map fun ω => S.trajectory ω n) (gibbsMeasure V))
      atTop (𝓝 0) := by
  have data := gibbs_probability_and_atoms V finite
  let := data.2.1
  refine ⟨?_, (metropolis_original_ergodic_limits S (gibbsMeasure V) (fun x => (data.2.2 x).2)
      R nr rows symm irr original).2.2.2.2 aper⟩
  intro x y h
  rw [mhAcceptance,ite_eq_left h,←(gibbs_energy_order_and_ratio V finite y x).2.2]
  congr 1;ring

theorem metropolis_constant_energy_uniform {E : Type*} [Fintype E] [Nonempty E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (c : ℝ) :
    IsProbabilityMeasure (gibbsMeasure (fun _ : E => c)) ∧
    ∀ x : E, (gibbsMeasure (fun _ : E => c)).real {x} = (Fintype.card E : ℝ)⁻¹ :=
  ⟨(gibbs_probability_and_atoms _ (hasSum_fintype _).summable).2.1, constant_energy_uniform_gibbs c⟩

end ProSto.Markov
