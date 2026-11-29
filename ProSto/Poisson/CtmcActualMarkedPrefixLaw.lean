import ProSto.Poisson.CtmcActualMarkedJumps

/-! The live marked-prefix measure is obtained from the proved generator
prefix law by cumulative sums. This retains the absolute jump times and
state history jointly, including null histories and absorbing boundaries. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_actual_marked_prefix_on_states (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q,Measurable (A q)) (rate : E → ℝ) (hr : ∀ x,0 < rate x)
    (hlaw : ∀ q,HasLaw (A q) (expMeasure (rate q.1)) S.measure) (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (x : ℕ → E) (r : ℕ) :
    (S.measure.restrict (S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r)).map
      (sourceCtmcKilledPrefix r ∘ sourceCtmcActualMarkedPath S A) =
      (sourceCtmcGeneratorPrefixLaw S.initialLaw (sourceCtmcGenerator rate S.transition) x r).map
        (sourceCtmcPrefixFromDurations x r) := by
  letI := S.probability
  let C := S.trajectory ⁻¹' sourceCtmcFiniteJumpStateEvent x r
  have hC : MeasurableSet C := sourceCtmcFiniteJumpStateEvent_measurable S x r
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  have hJ := sourceCtmcActualJumpTime_eq_embedded_ae S A rate hr hlaw hnonexplosion
  have hg := Filter.Eventually.filter_mono (Measure.absolutelyContinuous_restrict (μ := S.measure) (s := C)).ae_le
    (hp.and hJ)
  have he : sourceCtmcKilledPrefix r ∘ sourceCtmcActualMarkedPath S A =ᵐ[S.measure.restrict C]
      sourceCtmcPrefixFromDurations x r ∘ sourceCtmcActualDurationVector S A r := by
    filter_upwards [hg,ae_restrict_mem hC] with ω hgood hω
    have hf : sourceCtmcEmbeddedIndex (S.trajectory ω) r ≠ ⊤ := by
      obtain ⟨u,hu,_⟩ := hω r le_rfl
      rw [hu]
      exact WithTop.coe_ne_top
    funext j
    obtain ⟨u,hu,hx⟩ := hω j.val (by omega)
    have hfin : sourceCtmcEmbeddedIndex (S.trajectory ω) j.val ≠ ⊤ := by rw [hu]; exact WithTop.coe_ne_top
    change sourceCtmcActualMark S A j.val ω = sourceCtmcPrefixFromDurations x r
      (sourceCtmcActualDurationVector S A r ω) j
    unfold sourceCtmcActualMark sourceCtmcPrefixFromDurations
    rw [ite_eq_right hfin]
    apply congrArg Sum.inl
    apply Prod.ext
    · unfold sourceCtmcEmbeddedState
      rw [hu]
      change S.trajectory ω u = x j.val
      exact hx
    · exact (sourceCtmc_actual_cumulative_durations S A ω r hgood.1 hgood.2 hf j).symm
  have hV := sourceCtmcActualDurationVector_aemeasurable S A hA rate hr hlaw hnonexplosion r
  rw [Measure.map_congr he]
  rw [← AEMeasurable.map_map_of_aemeasurable (sourceCtmcPrefixFromDurations_measurable x r).aemeasurable hV.restrict]
  rw [sourceCtmc_actual_generator_prefix_law S A hA rate hr hlaw hi hZA hnonexplosion x r]

end ProSto.Poisson
