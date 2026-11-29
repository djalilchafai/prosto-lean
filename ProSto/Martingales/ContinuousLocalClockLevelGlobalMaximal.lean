import ProSto.Martingales.ContinuousLocalClockLevelMartingale
import ProSto.Brownian.WienerIntegralDoobFiniteSets
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The global maximal energy is derived from finite sets of actual times,
uniform clock-level energy, monotone convergence, and raw path continuity.
There is no supplied global maximal or tail-bound contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_dense_squaredSup {Ω : Type*} (N : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => N t ω)) (ω : Ω) :
    (⨆ k : ℕ, ENNReal.ofReal ((N (TopologicalSpace.denseSeq ℝ≥0 k) ω)^2))=
      ⨆ t : ℝ≥0, ENNReal.ofReal ((N t ω)^2) := by
  let f : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal ((N t ω)^2)
  have hf : Continuous f := ENNReal.continuous_ofReal.comp ((hc ω).pow 2)
  change (⨆ k : ℕ, f (TopologicalSpace.denseSeq ℝ≥0 k))=⨆ t : ℝ≥0, f t
  rw [← iSup_range']
  have hd : Dense (Set.range (TopologicalSpace.denseSeq ℝ≥0)) := TopologicalSpace.denseRange_denseSeq ℝ≥0
  exact hd.ciSup' hf

/-- Uniform finite energy at the clock level controls the supremum over
all actual nonnegative times, not just a caller-chosen countable grid. -/
theorem continuousLocal_clockLevel_global_maximal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (n : ℕ) :
    let τ := brownianLevelHittingTime A ((n : ℝ)+1)
    ∫⁻ ω, ⨆ t : ℝ≥0, ENNReal.ofReal ((stoppedProcess M τ t ω)^2) ∂P ≤
      ENNReal.ofReal (4*((n : ℝ)+1)) := by
  classical
  let τ := brownianLevelHittingTime A ((n : ℝ)+1)
  let N := stoppedProcess M τ
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  let G : Finset ℕ → Ω → ℝ≥0∞ := fun s ω => ⨆ i ∈ s, ENNReal.ofReal ((N (q i) ω)^2)
  have hN := continuousLocal_clockLevel_martingale hcomplete hA hcM hM0 hcA hA0 n
  have hcN := continuousLocal_raw_stopped_continuous M hcM τ
  have h2 := fun t => (continuousLocal_clockLevel_secondMoment hcomplete hA hcM hM0 hcA hA0 n t).1
  have hg : ∀ s, AEMeasurable (G s) P := by
    intro s
    exact (Measurable.iSup (fun i => Measurable.iSup (fun (_hi : i ∈ s) =>
      ENNReal.measurable_ofReal.comp (((hN.stronglyMeasurable (q i)).mono (F.le _)).measurable.pow_const 2)))).aemeasurable
  have hd : Directed (fun f g : Ω → ℝ≥0∞ => f ≤ g) G := by
    intro s u
    refine ⟨s∪u,?_,?_⟩ <;> intro ω <;> apply iSup_le <;> intro i <;> apply iSup_le <;> intro hi
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_left _ hi) le_rfl)
    · exact le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_right _ hi) le_rfl)
  have hb (s : Finset ℕ) : ∫⁻ ω, G s ω ∂P ≤ ENNReal.ofReal (4*((n : ℝ)+1)) := by
    let T : ℝ≥0 := ∑ i ∈ s, q i
    have htime : ∀ t ∈ s.image q, t ≤ T := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.single_le_sum (fun j hj => bot_le) hi
    have hh := sourceWiener_finite_time_doob P F N hN T (s.image q) htime h2
    have he (ω : Ω) : G s ω=⨆ u : s.image q, ENNReal.ofReal ((N u ω)^2) := by
      simp only [G,iSup_subtype,Finset.iSup_finset_image]
    calc
      _ ≤ ENNReal.ofReal (4*∫ ω, (N T ω)^2 ∂P) := by simpa only [he] using hh
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (continuousLocal_clockLevel_secondMoment hcomplete hA hcM hM0 hcA hA0 n T).2 (by norm_num))
  calc
    _ = ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal ((N (q k) ω)^2) ∂P := by
      apply lintegral_congr_ae
      exact Eventually.of_forall (fun ω => (continuousLocal_dense_squaredSup N hcN ω).symm)
    _ = ∫⁻ ω, ⨆ s : Finset ℕ, G s ω ∂P := by
      congr 1
      funext ω
      exact iSup_eq_iSup_finset _
    _ = ⨆ s : Finset ℕ, ∫⁻ ω, G s ω ∂P := lintegral_iSup_directed hg hd
    _ ≤ _ := iSup_le hb

end
end ProSto.Martingales
