import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.ConstructCmCountableStateRecurrence

/-!
# The source inverse-CDF recursion works for every iid uniform sequence

Source: `ch-markov.tex:construct-cm`. The functions are the actual encoded
inverse-CDF samplers. They are chosen once from ν,K, before choosing the
sample space or the driving uniforms. The original Markov conditional rule
is derived via the actual canonical recursion and the iid product law.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
noncomputable section
namespace ProSto.Markov
universe u v
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Original-data construction on any sample space carrying iid uniforms. -/
def sourceConstructCmOnIid
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (U : ℕ → Ω → ↑unitInterval)
    (hm : ∀ n, Measurable (U n)) (hind : iIndepFun U μ)
    (hlaw : ∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) :
    SourceMarkovProcess Ω E := by
  let W : Ω → UniformSequence := fun ω n => U n ω
  have hw : Measurable W := measurable_pi_iff.mpr hm
  have hwlaw : μ.map W = uniformSequenceMeasure := by
    have hi := hind.map_fun_eq_infinitePi_map hm
    change μ.map W = Measure.infinitePi (fun n => μ.map (U n)) at hi
    rw [show (fun n => μ.map (U n)) = (fun _ : ℕ => (volume : Measure ↑unitInterval)) by
      funext n
      exact (hlaw n).map_eq] at hi
    exact hi
  let C := ProSto.Poisson.nonExplosionConstructCmPath ν hν K hK default
  have hc : Measurable C := ProSto.Poisson.measurable_nonExplosionConstructCmPath ν hν K hK default
  let L := canonicalSourceLaw ν hν K hK default
  have hpath : μ.map (C ∘ W) = L.measure := by
    rw [← Measure.map_map hc hw, hwlaw]
    rfl
  exact sourceMarkovProcess_of_trajectory_law μ inferInstance (C ∘ W) (hc.comp hw) L hpath

/-- Full original theorem: measurable f,g chosen independently of all driving spaces. -/
theorem constructCm_full_source_theorem
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E), Measurable f ∧ Measurable g ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : ℕ → Ω → ↑unitInterval),
        (∀ n, Measurable (U n)) → iIndepFun U μ →
        (∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) →
        ∃ S : SourceMarkovProcess Ω E, S.measure = μ ∧ S.initialLaw = ν ∧ S.transition = K ∧
          (∀ ω, S.trajectory ω 0 = f (U 0 ω)) ∧
          (∀ n ω, S.trajectory ω (n + 1) = g (S.trajectory ω n, U (n + 1) ω)) := by
  classical
  have hs : ∃ x, 0 < ν x := by
    by_contra h
    push Not at h
    have hz : ∀ x, ν x = 0 := fun x => le_antisymm (h x) bot_le
    simp [hz] at hν
  let default := Classical.choose hs
  let f := constructCmInitialSamplerOnE ν hν default
  let g : E × ↑unitInterval → E := fun z => constructCmTransitionSamplerOnE K hK default z.1 z.2
  have hfm : Measurable f := by
    exact (measurable_constructCmEState ν hν K hK default 0).comp
      (measurable_pi_iff.mpr (fun _ : ℕ => measurable_id))
  have hgm : Measurable g := measurable_constructCmTransitionSamplerOnE_joint K hK default
  refine ⟨f, g, hfm, hgm, ?_⟩
  intro Ω _ μ _ U hm hind hlaw
  let S := sourceConstructCmOnIid μ ν hν K hK default U hm hind hlaw
  exact ⟨S, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

end ProSto.Markov
