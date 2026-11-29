import ProSto.Martingales.ContinuousLocalL2QuadraticApproximation
import ProSto.Martingales.ContinuousLocalL2CompactEnvelope
import ProSto.Martingales.ContinuousLocalL2PastMultiplier
import ProSto.Martingales.ContinuousLocalCompactDominationMartingale
import ProSto.Martingales.ContinuousLocalCompletedMartingaleReflection
import ProSto.Martingales.ContinuousLocalCompletedGlobalQuadraticPair
import ProSto.Martingales.ContinuousLocalQuadraticCenteredPathTransport

/-! Genuine original-filtration true compensated-square martingales in the
continuous true-L2 domain. Source quadratic sums give clock integrability;
actual compact Doob envelopes and localized dominated convergence give true
martingales on the auxiliary model, then actual adaptation reflects them to
the original filtration. The reverse lemma takes the actual source-QV object;
its clock moments and compensated martingales are derived. Primitive clock
existence is separate. No original completeness premise is added, and the
unrestricted continuous-local domain remains separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_true_l2_actualQV_compensators {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P)
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    Martingale (fun t ω => (M t ω-M 0 ω)^2-A t ω) F P ∧
      Martingale (fun t ω => (M t ω)^2-(M 0 ω)^2-A t ω) F P ∧
      Martingale (fun t ω => (M t ω)^2-A t ω) F P := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  have hlocal := continuousSourceMartingale_isLocal hM hc
  obtain ⟨X,C,hi,hq,hxc,hx0,hcc,hc0,hcm,heM⟩ :=
    continuousLocal_completed_global_quadratic_pair P F M hlocal
  have hQA := continuousLocalNullAugmentation_quadraticVariation P.completion
    (continuousLocalCompletionFiltration P F) (continuousLocalCompletion_quadraticVariation P F hA)
  have hQM := continuousLocal_actualQV_of_centered_paths hq heM
  have heA := hQA.indistinguishable hQM
  let U : ℝ≥0 → Ω → ℝ := fun t ω => (M t ω-M 0 ω)^2-A t ω
  let W : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω => (X t ω-X 0 ω)^2-C t ω
  have heUW : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, U t ω=W t ω := by
    filter_upwards [heM,heA] with ω hm ha
    intro t
    dsimp only [U,W]
    rw [hx0 ω,sub_zero,← hm t,← ha t]
  have hdom : ∀ T : ℝ≥0, ∃ Z : NullMeasurableSpace Ω P → ℝ, Integrable Z P.completion ∧
      ∀ᵐ ω ∂P.completion, ∀ t ≤ T, |W t ω| ≤ Z ω := by
    intro T
    obtain ⟨hEnvInt,hEnvBound⟩ := continuousLocal_l2_compact_envelope hM hc h2 T
    let H := continuousLocal_compactSquareEnvelope P M hc T
    let Z : Ω → ℝ := fun ω => 4*H ω+A T ω
    have hZInt : Integrable Z P := (hEnvInt.const_mul 4).add
      (continuousLocal_true_l2_actualQV_integrable hM h2 hA T)
    have hZm : Measurable Z :=
      (measurable_const.mul (continuousLocal_compactSquareEnvelope_measurable P M
        (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) hc T)).add
        ((hA.adapted T).mono (F.le T)).measurable
    have hZI : Integrable (fun ω : NullMeasurableSpace Ω P => Z ω) P.completion :=
      (ProSto.Basics.iidRealLIL_completion_integrable P Z hZm).mpr hZInt
    refine ⟨fun ω => Z ω,hZI,?_⟩
    have hEnvAux := (continuousLocalCompletion_ae_iff P _).2 hEnvBound
    have hMonoAux := (continuousLocalCompletion_ae_iff P _).2 hA.monotone_ae
    have hZeroAux := (continuousLocalCompletion_ae_iff P _).2 hA.zero_ae
    filter_upwards [heUW,hEnvAux,hMonoAux,hZeroAux] with ω hu hEnv hm hz
    intro t ht
    rw [← hu t]
    change |(M t ω-M 0 ω)^2-A t ω| ≤ 4*H ω+A T ω
    have hAt : 0 ≤ A t ω := by
      have hh := hm (show (0 : ℝ≥0) ≤ t from bot_le)
      change A 0 ω ≤ A t ω at hh
      exact hz ▸ hh
    have hs : (M t ω-M 0 ω)^2 ≤ 4*H ω := by
      have h1 := hEnv t ht
      have h0 := hEnv 0 (show (0 : ℝ≥0) ≤ T from bot_le)
      nlinarith [sq_nonneg (M t ω+M 0 ω)]
    calc
      _ ≤ |(M t ω-M 0 ω)^2|+|A t ω| := abs_sub _ _
      _ = (M t ω-M 0 ω)^2+A t ω := by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg hAt]
      _ ≤ _ := add_le_add hs (hm ht)
  have hW : Martingale W (continuousLocalCompletedAugmentedFiltration P F) P.completion :=
    continuousLocal_compactly_dominated_isMartingale hi.compensated_local hdom
  have hU : StronglyAdapted F U := fun t =>
    ((hM.stronglyMeasurable t).sub ((hM.stronglyMeasurable 0).mono (F.mono bot_le))).pow 2 |>.sub (hA.adapted t)
  have hUbase : StronglyAdapted (continuousLocalCompletionFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => U t ω) := hU
  have hUa : StronglyAdapted (continuousLocalCompletedAugmentedFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => U t ω) := fun t =>
    (hUbase t).mono (brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) t)
  have hUMa := hW.congr hUa (fun t => heUW.mono (fun ω hω => (hω t).symm))
  have hUM : Martingale U F P := continuousLocal_martingale_of_completed_augmentation P F U hU hUMa
  have hV : Martingale (fun t ω => (M t ω)^2-(M 0 ω)^2-A t ω) F P := by
    convert hUM.add ((continuousLocal_l2_initial_product_martingale hM h2).smul (2 : ℝ)) using 1
    funext t ω
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    dsimp only [U]
    ring
  have h0 := martingale_const_fun F P (hM.stronglyMeasurable 0 |>.pow 2) (h2 0).integrable_sq
  have hS : Martingale (fun t ω => (M t ω)^2-A t ω) F P := by
    convert hV.add h0 using 1
    funext t ω
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  exact ⟨hUM,hV,hS⟩

end
end ProSto.Martingales
