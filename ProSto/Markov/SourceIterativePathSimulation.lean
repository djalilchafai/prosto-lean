import ProSto.Markov.ConstructCmFullSourceTheorem

/-! Simulating a single trajectory by successive sampling, and the universal
uniform-driven recursion, in the Markov chapter at lines 1067–1084. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
namespace ProSto.Markov

universe u v
variable {E : Type u}

/-- A single sequence of input values produces a single trajectory. -/
def recursivelySampledPath (f : ↑unitInterval → E) (g : E × ↑unitInterval → E)
    (u : UniformSequence) : ℕ → E
  | 0 => f (u 0)
  | n + 1 => g (recursivelySampledPath f g u n, u (n+1))

/-- The two recursion equations hold pointwise for every supplied trajectory of inputs. -/
theorem recursivelySampledPath_equations (f : ↑unitInterval → E) (g : E × ↑unitInterval → E)
    (u : UniformSequence) :
    recursivelySampledPath f g u 0 = f (u 0) ∧
    ∀ n, recursivelySampledPath f g u (n+1) = g (recursivelySampledPath f g u n, u (n+1)) :=
  ⟨rfl, fun _ => rfl⟩

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The deterministic recursion with the book's inverse-CDF samplers is the
trajectory used in the canonical path-law construction. -/
private theorem simulatedPath_eq_canonical (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (d : E) (u : UniformSequence) :
    recursivelySampledPath (constructCmInitialSamplerOnE ν hν d)
      (fun z => constructCmTransitionSamplerOnE K hK d z.1 z.2) u =
        ProSto.Poisson.nonExplosionConstructCmPath ν hν K hK d u := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change constructCmTransitionSamplerOnE K hK d _ _ = constructCmTransitionSamplerOnE K hK d _ _
    rw [ih]
    rfl

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem normalized_mass_nonempty (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) : Nonempty E := by
  by_contra! h
  simp at hν

/-- The same f and g implement the prescribed initial and row laws on a
single uniform input and produce the required chain for every choice of
probability space and iid uniform sequence. -/
theorem uniform_recursion_on_every_driving_space
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E),
      Measurable f ∧ Measurable g ∧
      (volume : Measure ↑unitInterval).map f = Measure.sum (fun y => ν y • Measure.dirac y) ∧
      (∀ x, (volume : Measure ↑unitInterval).map (fun u => g (x,u)) =
        Measure.sum (fun y => K x y • Measure.dirac y)) ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : ℕ → Ω → ↑unitInterval), (∀ n, Measurable (U n)) → iIndepFun U μ →
        (∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) →
        ∃ S : SourceMarkovProcess Ω E,
          S.measure = μ ∧ S.initialLaw = ν ∧ S.transition = K ∧
          S.trajectory = (fun ω => recursivelySampledPath f g (fun n => U n ω)) := by
  let d := Classical.choice (normalized_mass_nonempty ν hν)
  let f := constructCmInitialSamplerOnE ν hν d
  let g : E × ↑unitInterval → E := fun z => constructCmTransitionSamplerOnE K hK d z.1 z.2
  have hf : Measurable f := (measurable_constructCmEState ν hν K hK d 0).comp
    (measurable_pi_iff.mpr (fun _ : ℕ => measurable_id))
  refine ⟨f, g, hf, measurable_constructCmTransitionSamplerOnE_joint _ _ _,
    constructCmInitialSamplerOnE_map_law _ _ _, constructCmTransitionSamplerOnE_map_law _ _ _, ?_⟩
  intro Ω _ μ _ U hm hi hu
  let S := sourceConstructCmOnIid μ ν hν K hK d U hm hi hu
  exact ⟨S, rfl, rfl, rfl, funext (fun ω => (simulatedPath_eq_canonical ν hν K hK d (fun i => U i ω)).symm)⟩

/-- Given an actual chain, successive draws with the correct initial and row
laws reproduce its complete trajectory law. The transition sampler works for
every state, including states omitted by the initial law. -/
theorem successive_draws_reproduce_trajectory {Ω : Type v} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E),
      Measurable f ∧ Measurable g ∧
      (volume : Measure ↑unitInterval).map f = Measure.sum (fun y => S.initialLaw y • Measure.dirac y) ∧
      (∀ x, (volume : Measure ↑unitInterval).map (fun u => g (x,u)) =
        Measure.sum (fun y => S.transition x y • Measure.dirac y)) ∧
      uniformSequenceMeasure.map (recursivelySampledPath f g) = S.measure.map S.trajectory := by
  obtain ⟨f, g, hf, hg, hν, hK, universal⟩ := uniform_recursion_on_every_driving_space.{u, 0}
    S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum
  have hm (i : ℕ) : Measurable (uniformCoordinate i) := measurable_pi_apply i
  obtain ⟨R, hP, hinit, hrow, hpath⟩ := universal UniformSequence uniformSequenceMeasure
    uniformCoordinate hm uniformCoordinates_iid
    (fun n => ⟨(hm n).aemeasurable, uniformCoordinate_map_law n⟩)
  have hlaw := sourceMarkovProcess_law_unique R S hinit hrow
  rw [hP, hpath] at hlaw
  exact ⟨f, g, hf, hg, hν, hK, hlaw⟩

end ProSto.Markov
