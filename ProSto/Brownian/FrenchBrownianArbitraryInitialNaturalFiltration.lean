import ProSto.Brownian.BrownianInitialIndependenceReassociation
import ProSto.Brownian.FrenchBrownianInitialProcessIndependence
import ProSto.Brownian.BmFourierLaplaceFiniteIncrementEquivalence

/-! French118–139 with arbitrary initial value implies independence of each
future increment from the actual whole natural past on the same original
space. This is an arbitrary-start FromStart extension, not the printed
zero-start filtered definition. No moment or Gaussianity of B0 is required.
The Markov/Lévy prose263–274 and994–997 requires further path-law conclusions;
this module supplies the primitive filtered bridge only. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsFrenchSourceBrownian.natural_increment_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
      (Filtration.natural B (fun r => (hB.toIsEnglishSourceBrownian.measurable r).stronglyMeasurable) s) P := by
  let C := sourceCenteredProcess B
  have hc : IsEnglishSourceBrownian d P C := hB.toIsEnglishSourceBrownian.center
  have h0 : ∀ᵐ ω ∂P, C 0 ω = 0 := Filter.Eventually.of_forall (fun ω => sub_self _)
  have hind := sourceBrownian_independent_increments_natural P C hc.measurable h0
    hc.hasIndepIncrements hc.increment_law s t hst
  rw [Filtration.natural_eq_comap] at hind
  have hdy : IndepFun (fun ω => C t ω-C s ω) (fun ω (u : Iic s) => C u ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr hind
  let Φ : (ℝ≥0 → Fin d → ℝ) → (Fin d → ℝ) × (Iic s → Fin d → ℝ) :=
    fun f => (f t-f s,fun u => f u)
  have hmΦ : Measurable Φ :=
    ((measurable_pi_apply t).sub (measurable_pi_apply s)).prodMk
      (Measurable.of_eval (fun u : Iic s => measurable_pi_apply u.val))
  have ha : IndepFun (B 0) (fun ω => (C t ω-C s ω,fun u : Iic s => C u ω)) P :=
    hB.initial_independent_centered_process.comp measurable_id hmΦ
  have htriple := brownianInitial_independence_reassociate (B 0)
    (fun ω => C t ω-C s ω) (fun ω (u : Iic s) => C u ω)
    (hB.toIsEnglishSourceBrownian.measurable 0) ((hc.measurable t).sub (hc.measurable s))
    (Measurable.of_eval (fun u => hc.measurable u)) ha hdy
  have hmΨ : Measurable (fun p : (Fin d → ℝ) × (Iic s → Fin d → ℝ) =>
      fun u => p.2 u+p.1) :=
    Measurable.of_eval (fun u => ((measurable_pi_apply u).comp measurable_snd).add measurable_fst)
  have hfinal := htriple.comp measurable_id hmΨ
  change IndepFun (fun ω => C t ω-C s ω) (fun ω (u : Iic s) => C u ω+B 0 ω) P at hfinal
  have heD : (fun ω => C t ω-C s ω) = (fun ω => B t ω-B s ω) := by
    funext ω
    dsimp [C,sourceCenteredProcess]
    abel
  have heY : (fun ω (u : Iic s) => C u ω+B 0 ω) = (fun ω (u : Iic s) => B u ω) := by
    funext ω u
    exact sub_add_cancel _ _
  rw [heD,heY] at hfinal
  rw [Filtration.natural_eq_comap]
  exact (IndepFun_iff_Indep _ _ _).mp hfinal

theorem IsFrenchSourceBrownian.natural_fromStart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    IsSourceFilteredBrownianFromStart d P
      (Filtration.natural B (fun r => (hB.toIsEnglishSourceBrownian.measurable r).stronglyMeasurable)) B := by
  refine ⟨?_,hB.toIsEnglishSourceBrownian.continuous_ae,?_,?_⟩
  · intro t
    exact (Filtration.stronglyAdapted_natural
      (fun r => (hB.toIsEnglishSourceBrownian.measurable r).stronglyMeasurable) t).measurable
  · exact fun s t hst => hB.toIsEnglishSourceBrownian.increment_law s t hst.le
  · exact fun s t hst => hB.natural_increment_independent s t hst.le

end ProSto.Brownian
