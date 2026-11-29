import ProSto.Markov.SourceGibbsLowTemperature
import ProSto.Markov.SourceMetropolisErgodicConsequences
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! The martingale proof at the observation epochs of a slowly cooled algorithm. -/
open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped Topology ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]

/-- The kernels here are full plateau transitions. On their actual trajectory
space Lévy's compensator test turns a uniform summable row bound into
eventual attainment of the global optimum at every observation epoch. -/
theorem annealing_epoch_martingale_test (initial : Measure E) [IsProbabilityMeasure initial]
    (Q : ℕ → E → ProbabilityMeasure E) (M : Set E) (ε : ℕ → ℝ)
    (summable : Summable ε) (bound : ∀ k x, (Q k x : Measure E).real Mᶜ ≤ ε k) :
    ∃ P : ProbabilityMeasure (ℕ → E), (P : Measure (ℕ → E)).map (fun ω => ω 0) = initial ∧
      (∀ k, condDistrib (fun ω : ℕ → E => ω (k+1)) (Preorder.frestrictLe k) P
        =ᵐ[(P : Measure (ℕ → E)).map (Preorder.frestrictLe k)] Kernel.ofFunOfCountable (fun h : Finset.Iic k → E =>
            (Q k (h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) : Measure E))) ∧
      (∀ᵐ ω ∂(P : Measure (ℕ → E)), ∀ᶠ k in atTop, ω k ∈ M) := by
  classical
  let κ k := Kernel.ofFunOfCountable (fun h : Finset.Iic k → E =>
    (Q k (h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) : Measure E))
  letI (k : ℕ) : IsMarkovKernel (κ k) := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Q _ _ : Measure E))⟩
  let P := Kernel.trajMeasure (X := fun _ : ℕ => E) initial κ
  have hk (k : ℕ) : condDistrib (fun ω : ℕ → E => ω (k+1)) (Preorder.frestrictLe k) P
      =ᵐ[P.map (Preorder.frestrictLe k)] κ k := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => E)
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)
  have prefLaw : P.map (Preorder.frestrictLe 0) = initial.map e.symm := by
    dsimp only [P]
    rw [Kernel.trajMeasure,Measure.map_comp _ _ (by fun_prop),Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self,Measure.id_comp]
  have init : P.map (fun ω => ω 0) = initial := by
    calc
      _ = (P.map (Preorder.frestrictLe 0)).map e := (Measure.map_map e.measurable (measurable_frestrictLe 0)).symm
      _ = initial := by rw [prefLaw,Measure.map_map e.measurable e.symm.measurable];simp
  refine ⟨⟨P,inferInstance⟩,init,hk,?_⟩
  let ℱ := Filtration.piLE (X := fun _ : ℕ => E)
  let bad (k : ℕ) := {ω : ℕ → E | ω k ∈ Mᶜ}
  have meas : MeasurableSet Mᶜ := Mᶜ.to_countable.measurableSet
  have adapt k : MeasurableSet[ℱ k] (bad k) := by
    rw [show ℱ k = _ from Filtration.piLE_eq_comap_frestrictLe k]
    exact ⟨(fun h : Finset.Iic k → E => h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' Mᶜ,
      (measurable_pi_apply _) meas,rfl⟩
  have condBound (k : ℕ) : ∀ᵐ ω ∂P, (P[(bad (k+1)).indicator (1 : (ℕ → E) → ℝ) | ℱ k]) ω ≤ ε k := by
    let f := Mᶜ.indicator (1 : E → ℝ)
    have test : Integrable (fun ω : ℕ → E => f (ω (k+1))) P := by
      exact (integrable_const (1 : ℝ)).indicator ((measurable_pi_apply (X := fun _ : ℕ => E) (k+1)) meas)
    have hc := condExp_ae_eq_integral_condDistrib (measurable_frestrictLe (X := fun _ : ℕ => E) k)
      (measurable_pi_apply (k+1)).aemeasurable (measurable_of_countable f).stronglyMeasurable test
    have cond := ae_of_ae_map (measurable_frestrictLe (X := fun _ : ℕ => E) k).aemeasurable (hk k)
    have eq : (bad (k+1)).indicator (1 : (ℕ → E) → ℝ) = fun ω => f (ω (k+1)) := by
      funext ω
      by_cases h : ω (k+1) ∈ Mᶜ
      · rw [Set.indicator_of_mem (show ω ∈ bad (k+1) from h)]
        exact (Set.indicator_of_mem h (1 : E → ℝ)).symm
      · rw [Set.indicator_of_notMem (show ω ∉ bad (k+1) from h)]
        exact (Set.indicator_of_notMem h (1 : E → ℝ)).symm
    rw [eq,show ℱ k = _ from Filtration.piLE_eq_comap_frestrictLe k]
    filter_upwards [hc,cond] with ω hc hκ
    rw [hc,hκ,integral_indicator meas]
    change (∫ _ in Mᶜ, (1 : ℝ) ∂(Q k (ω k) : Measure E)) ≤ ε k
    rw [setIntegral_one_eq_measureReal]
    exact bound k (ω k)
  have all := ae_all_iff.mpr condBound
  filter_upwards [all,MeasureTheory.ae_mem_limsup_atTop_iff P adapt] with ω hcond hlevy
  by_contra h
  have badOften : ∃ᶠ k in atTop, ω ∈ bad k := by simpa [Filter.Frequently,bad] using h
  have tends := hlevy.mp (mem_limsup_iff_frequently_mem.mpr badOften)
  have epos k : 0 ≤ ε k := ENNReal.toReal_nonneg.trans (bound k (Classical.choice ‹Nonempty E›))
  obtain ⟨n,hn⟩ := (tends.eventually_gt_atTop (∑' k, ε k)).exists
  exact (not_lt_of_ge ((Finset.sum_le_sum (fun k _ => hcond k)).trans
    (summable.sum_le_tsum (Finset.range n) (fun k _ => epos k)))) hn
end ProSto.Markov
