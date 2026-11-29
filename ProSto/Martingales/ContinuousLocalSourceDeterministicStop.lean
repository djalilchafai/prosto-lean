import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Actual deterministic stopping and localization interfaces. No continuous
optional-stopping theorem or stochastic-integral representation is assumed. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousSourceMartingale_deterministic_stop (hM : Martingale M F P) (c : ℝ≥0) :
    Martingale (fun t ω => M (min t c) ω) F P := by
  refine ⟨fun t => (hM.stronglyMeasurable (min t c)).mono (F.mono (min_le_left t c)), ?_⟩
  intro s t hst
  by_cases hs : s ≤ c
  · have hs' : s ≤ min t c := le_min hst hs
    simpa only [min_eq_left hs] using hM.condExp_ae_eq hs'
  · have hc : c ≤ s := le_of_not_ge hs
    have he : min s c=c := min_eq_right hc
    have ht : min t c=c := min_eq_right (hc.trans hst)
    change P[M (min t c) | F s] =ᵐ[P] M (min s c)
    rw [he,ht]
    exact Eventually.of_forall (congrFun (condExp_of_stronglyMeasurable (F.le s)
      ((hM.stronglyMeasurable c).mono (F.mono hc)) (hM.integrable c)))

/-- Every continuous genuine martingale belongs to the centered local class;
this does not impose an extra integrability assumption on later local inputs. -/
lemma continuousSourceMartingale_isLocal (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    IsSourceContinuousLocalMartingale F P M := by
  let L : SourceContinuousLocalizingSequence F P := {
    time := fun _ _ => ⊤
    stopping := fun _ t => by simp
    monotone_ae := Eventually.of_forall (fun _ => monotone_const)
    diverges_ae := Eventually.of_forall (fun _ _ => Eventually.of_forall (fun _ => le_top)) }
  refine ⟨hM.stronglyAdapted,hc,L,?_⟩
  intro n
  change Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (fun _ => ⊤)) F P
  rw [stoppedProcess_const_top]
  have h0 := martingale_const_fun F P (hM.stronglyMeasurable 0) (hM.integrable 0)
  exact hM.sub h0

end
end ProSto.Martingales
