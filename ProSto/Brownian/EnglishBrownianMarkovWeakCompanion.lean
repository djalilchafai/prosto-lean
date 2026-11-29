import ProSto.Brownian.EnglishBrownianMarkovShift
import ProSto.Brownian.FrenchBrownianArbitraryInitialNaturalFiltration

/-! The original deterministic-time weak Markov assertion, including
independence of the whole shifted future as a product-measurable process,
under the actual arbitrary-initial strong-French definition. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.centered_shift_independent_centered_past
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) (T : ℝ≥0) :
    IndepFun (fun ω u => sourceShiftedBrownian (sourceCenteredProcess B) T u ω)
      (fun ω (v : Iic T) => sourceCenteredProcess B v ω) P := by
  let C := sourceCenteredProcess B
  have hC := hB.center
  have hG := hB.center_isGaussianProcess
  have hF := sourceBrownian_natural_from_finite hC.measurable
    (Filter.Eventually.of_forall (fun ω => sub_self (B 0 ω))) hC.continuous_ae
    hC.hasIndepIncrements hC.increment_law
  let X : (Fin d × ℝ≥0) → Ω → ℝ := fun p ω => C (T+p.2) ω p.1-C T ω p.1
  let Y : (Fin d × Iic T) → Ω → ℝ := fun p ω => C p.2 ω p.1
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    apply hG.of_isGaussianProcess
    rintro (p | p)
    · refine ⟨{T+p.2,T},
        { toFun x := x ⟨T+p.2,by simp⟩ p.1-x ⟨T,by simp⟩ p.1
          map_add' x y := by simp;ring
          map_smul' c x := by simp;ring },fun ω => rfl⟩
    · refine ⟨{(p.2 : ℝ≥0)},
        { toFun x := x ⟨(p.2 : ℝ≥0),by simp⟩ p.1
          map_add' x y := by simp
          map_smul' c x := by simp },fun ω => rfl⟩
  have hX (p : Fin d × ℝ≥0) : Measurable (X p) :=
    ((measurable_pi_apply p.1).comp (hC.measurable (T+p.2))).sub
      ((measurable_pi_apply p.1).comp (hC.measurable T))
  have hY (p : Fin d × Iic T) : Measurable (Y p) :=
    (measurable_pi_apply p.1).comp (hC.measurable p.2)
  have hcov (p : Fin d × ℝ≥0) (q : Fin d × Iic T) : covariance (X p) (Y q) P=0 := by
    have hi := hF.increment_indep_le T (T+p.2) (by exact le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ p.2 from zero_le))
    have ha : Measurable[(Filtration.natural C (fun r => (hC.measurable r).stronglyMeasurable)) T]
        (Y q) := by
      have hv := (Filtration.stronglyAdapted_natural
        (fun r => (hC.measurable r).stronglyMeasurable) q.2).measurable
      have hv' := hv.mono ((Filtration.natural C
        (fun r => (hC.measurable r).stronglyMeasurable)).mono q.2.prop) le_rfl
      exact (measurable_pi_apply q.1).comp hv'
    have hi' : IndepFun (fun ω => C (T+p.2) ω-C T ω) (Y q) P :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right hi ha.comap_le)
    have hs := hi'.comp (measurable_pi_apply p.1) measurable_id
    exact hs.covariance_eq_zero (hXY.hasGaussianLaw_eval (.inl p)).memLp_two
      (hXY.hasGaussianLaw_eval (.inr q)).memLp_two
  have hi := hXY.indepFun_of_covariance_eq_zero (fun p => (hX p).aemeasurable)
    (fun p => (hY p).aemeasurable) hcov
  let RX : ((Fin d × ℝ≥0) → ℝ) → ℝ≥0 → Fin d → ℝ := fun f u i => f (i,u)
  let RY : ((Fin d × Iic T) → ℝ) → Iic T → Fin d → ℝ := fun f u i => f (i,u)
  exact hi.comp (φ := RX) (ψ := RY)
    (Measurable.of_eval (fun u => Measurable.of_eval (fun i => measurable_pi_apply (i,u))))
    (Measurable.of_eval (fun u => Measurable.of_eval (fun i => measurable_pi_apply (i,u))))

theorem IsFrenchSourceBrownian.shifted_future_independent_natural
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) (T : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω u => sourceShiftedBrownian B T u ω) inferInstance)
      (Filtration.natural B (fun r => (hB.measurable r).stronglyMeasurable) T) P := by
  let C := sourceCenteredProcess B
  let D := fun ω u => sourceShiftedBrownian C T u ω
  let Y := fun ω (u : Iic T) => C u ω
  have hC := hB.toIsEnglishSourceBrownian.center
  have hD : Measurable D := Measurable.of_eval fun u =>
    (hC.measurable (T+u)).sub (hC.measurable T)
  have hY : Measurable Y := Measurable.of_eval fun u => hC.measurable u
  let Φ : (ℝ≥0 → Fin d → ℝ) → (ℝ≥0 → Fin d → ℝ) × (Iic T → Fin d → ℝ) :=
    fun p => (fun u => p (T+u)-p T,fun u => p u)
  have hΦ : Measurable Φ :=
    (Measurable.of_eval (fun u => (measurable_pi_apply (T+u)).sub (measurable_pi_apply T))).prodMk
      (Measurable.of_eval (fun u : Iic T => measurable_pi_apply u.val))
  have ha : IndepFun (B 0) (fun ω => (D ω,Y ω)) P :=
    hB.initial_independent_centered_process.comp measurable_id hΦ
  have hi := brownianInitial_independence_reassociate (B 0) D Y (hB.measurable 0) hD hY ha
    (hB.toIsEnglishSourceBrownian.centered_shift_independent_centered_past T)
  let R : ((Fin d → ℝ) × (Iic T → Fin d → ℝ)) → Iic T → Fin d → ℝ :=
    fun p u => p.2 u+p.1
  have hR : Measurable R := Measurable.of_eval fun u =>
    ((measurable_pi_apply u).comp measurable_snd).add measurable_fst
  have hh := hi.comp measurable_id hR
  have heD : id ∘ D = (fun ω u => sourceShiftedBrownian B T u ω) := by
    funext ω u
    dsimp [D,C,sourceShiftedBrownian,sourceCenteredProcess]
    abel
  have heY : R ∘ (fun ω => (B 0 ω,Y ω)) = (fun ω (u : Iic T) => B u ω) := by
    funext ω u
    exact sub_add_cancel _ _
  rw [heD,heY] at hh
  rw [Filtration.natural_eq_comap]
  exact (IndepFun_iff_Indep _ _ _).mp hh

theorem IsFrenchSourceBrownian.natural_weak_markov
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    SourceNaturalWeakMarkov P B hB.measurable := by
  intro T _
  exact ⟨hB.toIsEnglishSourceBrownian.shift_isFrench T,sourceShiftedBrownian_zero B T,
    hB.shifted_future_independent_natural T⟩

end ProSto.Brownian
