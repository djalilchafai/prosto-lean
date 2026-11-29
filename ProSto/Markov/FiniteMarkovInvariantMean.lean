import ProSto.Markov.FiniteMarkovLiouville
import ProSto.Markov.SourceKernelLawMeasures
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual invariant probability defines the source mean functional;
invariance annihilates the actual generator. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def finiteMarkovMean (μ : Measure E) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x,f x*(μ {x}).toReal
  map_add' f g := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum,mul_assoc]

theorem finiteMarkovMean_apply (μ : Measure E) (f : E → ℝ) :
    finiteMarkovMean μ f=∑ x,f x*(μ {x}).toReal := rfl

theorem finiteMarkovMean_const (μ : Measure E) (hμ : IsProbabilityMeasure μ) (c : ℝ) :
    finiteMarkovMean μ (fun _ => c)=c := by
  letI := hμ
  have hh : (∑ x,(μ {x}).toReal)=1 := by
    simpa only [ProSto.Appendices.sourceProbabilityMass,tsum_fintype] using (ProSto.Appendices.sourceProbabilityMass_hasSum μ).tsum_eq
  rw [finiteMarkovMean_apply,← Finset.mul_sum,hh,mul_one]

theorem finiteMarkovMean_operator (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ) :
    finiteMarkovMean μ (finiteMarkovOperator K g)=finiteMarkovMean μ g := by
  letI := hμ
  have hi (y : E) : (∑ x,K x y*(μ {x}).toReal)=(μ {y}).toReal := by
    have hh := congrArg ENNReal.toReal (hInv y)
    change (∑' x,ENNReal.ofReal (K x y)*μ {x}).toReal=(μ {y}).toReal at hh
    rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ {x}))] at hh
    simpa only [tsum_fintype,ENNReal.toReal_mul,realKernelENN,ENNReal.toReal_ofReal (hK _ _)] using hh
  simp only [finiteMarkovMean_apply,finiteMarkovOperator_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ y,∑ x,(K x y*g y)*(μ {x}).toReal)=∑ y,g y*(∑ x,K x y*(μ {x}).toReal) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ y,g y*(μ {y}).toReal := by simp_rw [hi]

theorem finiteMarkovMean_generator (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ) :
    finiteMarkovMean μ (finiteMarkovGenerator K g)=0 := by
  change finiteMarkovMean μ (finiteMarkovOperator K g-g)=0
  rw [map_sub,finiteMarkovMean_operator K hK μ hμ hInv g,sub_self]

end ProSto.Markov
