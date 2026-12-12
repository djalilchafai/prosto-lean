import ProSto.Markov.SourceIterativePathSimulation
import ProSto.Basics.UniformFairBitsValueLaw
import Mathlib.Data.Nat.Pairing

/-! Actual path simulation and reduction of the iid uniforms to a single
sequence of fair coin tosses, Markov lines 1105–1112. -/

open MeasureTheory ProbabilityTheory ProSto.Basics
open scoped ENNReal unitInterval
namespace ProSto.Markov

/-- Every binary expansion, including the all-ones stream, defines a
point of the closed unit interval. -/
noncomputable def binaryClosedValue (b : FairBitSequence) : ↑unitInterval :=
  ⟨fairBitsValue b, fairBitsValue_mem_unit b⟩

private theorem binaryClosedValue_measurable : Measurable binaryClosedValue :=
  fairBitsValue_measurable.subtype_mk

private theorem binaryClosedValue_law : HasLaw binaryClosedValue volume fairBitSequenceLaw := by
  refine ⟨binaryClosedValue_measurable.aemeasurable, unitInterval.measurableEmbedding_subtypeVal.map_injective ?_⟩
  rw [Measure.map_map measurable_subtypeVal binaryClosedValue_measurable, unitInterval.measurePreserving_subtypeVal.map_eq]
  exact fairBitsValue_has_uniform_law.map_eq

/-- Time n uses exactly the bits with indices pair(n,k), one for each binary
digit k. Distinct time/digit pairs have distinct indices in the original stream. -/
noncomputable def fairStreamUniforms (b : FairBitSequence) : UniformSequence :=
  fun n => binaryClosedValue (fun k => b (Nat.pair n k))

private theorem fairStreamUniforms_measurable : Measurable fairStreamUniforms :=
  measurable_pi_iff.mpr fun n => binaryClosedValue_measurable.comp
    (measurable_pi_iff.mpr fun k => measurable_pi_apply (Nat.pair n k))

/-- Splitting one fair-bit stream into its rows and reading the binary digits
gives the whole product law of iid uniforms. -/
theorem fairStreamUniforms_product_law : HasLaw fairStreamUniforms uniformSequenceMeasure fairBitSequenceLaw := by
  let index : FairBitSequence → (ℕ × ℕ → Fin 2) := fun b q => b (Nat.pairEquiv q)
  let rows := MeasurableEquiv.curry ℕ ℕ (Fin 2)
  let decode : (ℕ → FairBitSequence) → UniformSequence := fun r n => binaryClosedValue (r n)
  have mi : Measurable index := measurable_pi_iff.mpr fun q => measurable_pi_apply _
  have md : Measurable decode := measurable_pi_iff.mpr fun n => binaryClosedValue_measurable.comp (measurable_pi_apply n)
  have hi : fairBitSequenceLaw.map index = Measure.infinitePi (fun _ : ℕ × ℕ => fairBitLaw) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => fairBitLaw) Nat.pairEquiv.injective
  have hr : (Measure.infinitePi (fun _ : ℕ × ℕ => fairBitLaw)).map rows =
      Measure.infinitePi (fun _ : ℕ => fairBitSequenceLaw) :=
    Measure.infinitePi_map_curry (fun (_ _ : ℕ) => fairBitLaw)
  have hd : (Measure.infinitePi (fun _ : ℕ => fairBitSequenceLaw)).map decode = uniformSequenceMeasure := by
    rw [show decode = (fun (r : ℕ → FairBitSequence) i => binaryClosedValue (r i)) by rfl,
      Measure.infinitePi_map_pi (fun _ : ℕ => fairBitSequenceLaw) (fun _ => binaryClosedValue_measurable)]
    simp only [binaryClosedValue_law.map_eq, uniformSequenceMeasure]
  refine ⟨fairStreamUniforms_measurable.aemeasurable, ?_⟩
  change fairBitSequenceLaw.map (decode ∘ rows ∘ index) = _
  rw [← Measure.map_map md (rows.measurable.comp mi), ← Measure.map_map rows.measurable mi, hi, hr, hd]

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- A single input yields the recursively simulated path; when its inputs
are iid uniforms the resulting path has the entire law of the source chain. -/
theorem original_chain_sampled_trajectory {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E), Measurable f ∧ Measurable g ∧
      (volume : Measure ↑unitInterval).map f = Measure.sum (fun x => S.initialLaw x • Measure.dirac x) ∧
      (∀ x, (volume : Measure ↑unitInterval).map (fun u => g (x,u)) =
        Measure.sum (fun y => S.transition x y • Measure.dirac y)) ∧
      (∀ u, recursivelySampledPath f g u 0 = f (u 0) ∧ ∀ n, recursivelySampledPath f g u (n+1) =
        g (recursivelySampledPath f g u n, u (n+1))) ∧
      uniformSequenceMeasure.map (recursivelySampledPath f g) = S.measure.map S.trajectory := by
  obtain ⟨f,g,hf,hg,hν,hK,hpath⟩ := successive_draws_reproduce_trajectory S
  exact ⟨f,g,hf,hg,hν,hK,recursivelySampledPath_equations f g,hpath⟩

/-- On any probability space carrying a single stream of fair coin tosses,
the same deterministic f,g give the requested source chain on that space.
The entire intermediate uniform sequence has its product law. -/
theorem markov_simulation_from_fair_bits
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E), Measurable f ∧ Measurable g ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → Fin 2), (∀ i, Measurable (B i)) → iIndepFun B μ →
        (∀ i, HasLaw (B i) fairBitLaw μ) →
        let U := fun ω => fairStreamUniforms (fun i => B i ω)
        HasLaw U uniformSequenceMeasure μ ∧
        ∃ S : SourceMarkovProcess Ω E, S.measure = μ ∧ S.initialLaw = ν ∧ S.transition = K ∧
          S.trajectory = (fun ω => recursivelySampledPath f g (U ω)) := by
  obtain ⟨f,g,hf,hg,_,_,h⟩ := uniform_recursion_on_every_driving_space ν hν K hK
  refine ⟨f,g,hf,hg,?_⟩
  intro Ω _ μ _ B mB iB hB U
  have m := measurable_pi_iff.mpr mB
  have jointB : HasLaw (fun ω i => B i ω) fairBitSequenceLaw μ := iB.hasLaw_infinitePi hB m.aemeasurable
  have jointU : HasLaw U uniformSequenceMeasure μ := fairStreamUniforms_product_law.comp jointB
  have mU : Measurable U := fairStreamUniforms_measurable.comp m
  have hl (n : ℕ) : HasLaw (fun ω => U ω n) (volume : Measure ↑unitInterval) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval)) n).hasLaw.comp jointU
  have hi : iIndepFun (fun n ω => U ω n) μ := (iIndepFun_iff_hasLaw_Pi_infinitePi hl mU.aemeasurable).mpr jointU
  exact ⟨jointU, h Ω μ (fun n ω => U ω n) (fun n => (measurable_pi_apply n).comp mU) hi hl⟩

end ProSto.Markov
