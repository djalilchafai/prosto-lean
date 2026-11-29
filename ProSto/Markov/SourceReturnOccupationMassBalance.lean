import ProSto.Markov.SourceInvariantGeneratorEigenvector
import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.SingletonExcursionRewardExpectation
import ProSto.Markov.MeanVisitsIrreducible

/-! Total mass, generator inequality and irreducible invariant occupation
of a point-start chain, French Markov chapter lines 1733–1749. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem return_occupation_mass_and_invariance (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x : E) :
    let L := canonicalSourceLawFrom K hr x
    let v := canonicalReturnOccupationWeight K hr x
    (∑' y,v y) = ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω) ∂L.measure ∧
    (∀ y, (∑' z, v z*K z y) ≤ v y) ∧
    (sourceStateRecurrent K hr x → ∀ y, (∑' z, v z*K z y) = v y) ∧
    ((∀ u w, sourceKernelLeads K u w) →
      (∀ y, 0<v y ∧ v y<⊤) ∧ (sourceStateRecurrent K hr x →
      chapterInvariantMeasure K (returnOccupationMeasure K hr x) ∧
      ∀ y : E, (returnOccupationMeasure K hr x) {y}=v y)) := by
  intro L v
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hr x
  have sub (y : E) : (∑' z, v z*K z y) ≤ v y := by
    have hh : (∑' z,K z y*v z) ≤ v y := sourceChain_meanVisits_subinvariant L x hx y
    simpa only [mul_comm (v _) (K _ _)] using hh
  have eqr (hc : sourceStateRecurrent K hr x) (y : E) : (∑' z, K z y*v z)=v y :=
    sourceChain_meanVisits_invariant_of_recurrent L x hx ((sourceStateRecurrent_iff_actual_return K hr x).mp hc) y
  refine ⟨sourceChain_meanVisits_total L x,sub,(fun hc y => by simpa only [mul_comm] using eqr hc y),?_⟩
  intro hi
  have hpos (y : E) : 0<v y ∧ v y<⊤ := sourceChain_meanVisits_pos_finite L x hx hi y
  refine ⟨hpos,fun hc => ?_⟩
  let μ := returnOccupationMeasure K hr x
  have hmass (y : E) : μ {y}=v y := Measure.sum_smul_dirac_singleton
  refine ⟨⟨?_,fun y => (hmass y).symm ▸ (hpos y).2.ne,?_⟩,hmass⟩
  · intro he; change μ=0 at he; have hz := hmass x; rw [he] at hz
    exact (hpos x).1.ne' hz.symm
  · intro y; change (∑' z, K z y*μ {z})=μ {y}
    simp only [hmass]; exact eqr hc y

theorem return_occupation_nonpositive_generator (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y, K x y=1) (x : E) (hf : ∀ y, canonicalReturnOccupationWeight K hr x y ≠ ⊤) :
    let v := canonicalReturnOccupationWeight K hr x
    (∀ y, ∃ d : ℝ, d ≤ 0 ∧ HasSum
      (fun z => (v z).toReal*((K z y).toReal-(if z=y then 1 else 0))) d) ∧
    (∀ f : E → ℝ≥0∞, (∑' z,v z*∑' y,K z y*f y) ≤ ∑' y,v y*f y) := by
  intro v
  have sub := (return_occupation_mass_and_invariance K hr x).2.1
  constructor
  · intro y
    let t := ∑' z,v z*K z y
    have hle : t ≤ v y := sub y
    have ht : t ≠ ⊤ := ne_top_of_le_ne_top (hf y) hle
    have hs := ENNReal.hasSum_toReal (f := fun z => v z*K z y) ht
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ht)] at hs
    have hd : HasSum (fun z : E => (v z).toReal * (if z=y then 1 else 0)) (v y).toReal := by
      convert hasSum_ite_eq y (v y).toReal using 1
      funext z; by_cases he : z=y <;> simp [he]
    refine ⟨t.toReal-(v y).toReal,sub_nonpos.mpr ((ENNReal.toReal_le_toReal ht (hf y)).mpr hle),?_⟩
    simpa only [mul_sub,ENNReal.toReal_mul] using hs.sub hd
  · intro f
    rw [←transition_positive_function_duality]
    exact ENNReal.tsum_le_tsum (fun y => mul_le_mul_left (sub y) _)

end ProSto.Markov
