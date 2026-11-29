import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! The intrinsic localized centered class retains arbitrary finite random
initial values. Neither these initial shifts nor their laws need moments. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

lemma continuousSourceLocal_initial_shift (hM : IsSourceContinuousLocalMartingale F P M)
    (C : Ω → ℝ) (hC : StronglyMeasurable[F 0] C) :
    IsSourceContinuousLocalMartingale F P (fun t ω => M t ω+C ω) := by
  rcases hM with ⟨hm,hc,L,hL⟩
  refine ⟨fun t => (hm t).add (hC.mono (F.mono bot_le)),?_,L,?_⟩
  · filter_upwards [hc] with ω hω
    exact hω.add continuous_const
  · intro n
    convert hL n using 1
    funext t ω
    unfold stoppedProcess
    ring

lemma continuousSourceConstant_isLocal (C : Ω → ℝ) (hC : StronglyMeasurable[F 0] C) :
    IsSourceContinuousLocalMartingale F P (fun _ ω => C ω) := by
  let L : SourceContinuousLocalizingSequence F P := {
    time := fun _ _ => ⊤
    stopping := fun _ t => by simp
    monotone_ae := Eventually.of_forall (fun _ => monotone_const)
    diverges_ae := Eventually.of_forall (fun _ _ => Eventually.of_forall (fun _ => le_top)) }
  refine ⟨fun t => hC.mono (F.mono bot_le),Eventually.of_forall (fun _ => continuous_const),L,?_⟩
  intro n
  convert (martingale_zero ℝ F P) using 1
  funext t ω
  simp [stoppedProcess]

lemma continuousSourceBracket_initial_shift (hA : IsSourceContinuousBracket F P M A)
    (C : Ω → ℝ) (hC : StronglyMeasurable[F 0] C) : IsSourceContinuousBracket F P (fun t ω => M t ω+C ω) A := by
  refine ⟨continuousSourceLocal_initial_shift hA.local_martingale C hC,hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,?_⟩
  convert hA.compensated_local using 1
  funext t ω
  ring

end
end ProSto.Martingales
