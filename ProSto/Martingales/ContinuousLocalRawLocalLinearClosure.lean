import ProSto.Martingales.ContinuousLocalRawStoppedLocal

/-! Actual linear closure of the centered continuous-local class for raw
continuous processes. A common localization is constructed by minima and
true stopped martingale stability; no joint-localization contract is input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_raw_add_isLocal (hM : IsSourceContinuousLocalMartingale F P M)
    (hN : IsSourceContinuousLocalMartingale F P N)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hcN : ∀ ω, Continuous (fun t => N t ω)) :
    IsSourceContinuousLocalMartingale F P (fun t ω => M t ω+N t ω) := by
  rcases hM with ⟨hm,hmc,L,hL⟩
  rcases hN with ⟨hn,hnc,K,hK⟩
  let J : SourceContinuousLocalizingSequence F P := {
    time := fun n ω => min (L.time n ω) (K.time n ω)
    stopping := fun n => (L.stopping n).min (K.stopping n)
    monotone_ae := by
      filter_upwards [L.monotone_ae,K.monotone_ae] with ω hl hk
      intro i j hij
      exact min_le_min (hl hij) (hk hij)
    diverges_ae := by
      filter_upwards [L.diverges_ae,K.diverges_ae] with ω hl hk
      intro t
      filter_upwards [hl t,hk t] with n hnL hnK
      exact le_min hnL hnK }
  refine ⟨fun t => (hm t).add (hn t),Eventually.of_forall (fun ω => (hcM ω).add (hcN ω)),J,?_⟩
  intro n
  have hMS := continuousLocal_raw_stopped_martingale P F
    (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) (hL n)
    (continuousLocal_raw_stopped_continuous _ (fun ω => (hcM ω).sub continuous_const) (L.time n))
    (K.time n) (K.stopping n)
  have hNS := continuousLocal_raw_stopped_martingale P F
    (stoppedProcess (fun t ω => N t ω-N 0 ω) (K.time n)) (hK n)
    (continuousLocal_raw_stopped_continuous _ (fun ω => (hcN ω).sub continuous_const) (K.time n))
    (L.time n) (L.stopping n)
  have hMS' : Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (J.time n)) F P := by
    simpa only [stoppedProcess_stoppedProcess',J,min_comm] using hMS
  have hNS' : Martingale (stoppedProcess (fun t ω => N t ω-N 0 ω) (J.time n)) F P := by
    simpa only [stoppedProcess_stoppedProcess',J] using hNS
  convert hMS'.add hNS' using 1
  funext t ω
  unfold stoppedProcess
  simp only [Pi.add_apply,Pi.neg_apply]
  ring

 theorem continuousLocal_raw_neg_isLocal (hM : IsSourceContinuousLocalMartingale F P M)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) :
    IsSourceContinuousLocalMartingale F P (fun t ω => -M t ω) := by
  rcases hM with ⟨hm,hmc,L,hL⟩
  refine ⟨fun t => (hm t).neg,Eventually.of_forall (fun ω => (hcM ω).neg),L,?_⟩
  intro n
  convert (hL n).neg using 1
  funext t ω
  unfold stoppedProcess
  simp only [Pi.add_apply,Pi.neg_apply]
  ring

 theorem continuousLocal_raw_sub_isLocal (hM : IsSourceContinuousLocalMartingale F P M)
    (hN : IsSourceContinuousLocalMartingale F P N)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hcN : ∀ ω, Continuous (fun t => N t ω)) :
    IsSourceContinuousLocalMartingale F P (fun t ω => M t ω-N t ω) := by
  simpa only [sub_eq_add_neg] using continuousLocal_raw_add_isLocal hM
    (continuousLocal_raw_neg_isLocal hN hcN) hcM (fun ω => (hcN ω).neg)

end
end ProSto.Martingales
