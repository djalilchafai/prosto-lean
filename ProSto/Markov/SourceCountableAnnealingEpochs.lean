import ProSto.Markov.SourceCountablePlateauAnnealing
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Countable-state epoch laws and the martingale compensator of suboptimal observations. -/
open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped Topology ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]

theorem countable_epoch_path_realization
    (ν : ℕ → ProbabilityMeasure E) (Q : ℕ → E → ProbabilityMeasure E)
    (step : ∀ k y, (ν (k+1) : Measure E) {y} =
      ∑' x, (ν k : Measure E) {x} * (Q k x : Measure E) {y}) :
    ∃ P : ProbabilityMeasure (ℕ → E),
      (∀ k, (P : Measure (ℕ → E)).map (fun ω => ω k) = ν k) ∧
      ∀ k, condDistrib (fun ω : ℕ → E => ω (k+1)) (Preorder.frestrictLe k) P
        =ᵐ[(P : Measure (ℕ → E)).map (Preorder.frestrictLe k)] Kernel.ofFunOfCountable (fun h : Finset.Iic k → E =>
            (Q k (h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) : Measure E)) := by
  classical
  let κ k := Kernel.ofFunOfCountable (fun h : Finset.Iic k → E =>
    (Q k (h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) : Measure E))
  letI (k : ℕ) : IsMarkovKernel (κ k) := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Q _ _ : Measure E))⟩
  let P := Kernel.trajMeasure (X := fun _ : ℕ => E) (ν 0 : Measure E) κ
  refine ⟨⟨P,inferInstance⟩,?_,fun k => Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => E)⟩
  intro k
  induction k with
  | zero =>
    let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)
    have prefLaw : P.map (Preorder.frestrictLe 0) = (ν 0 : Measure E).map e.symm := by
      dsimp only [P]
      rw [Kernel.trajMeasure,Measure.map_comp _ _ (by fun_prop),Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self,Measure.id_comp]
    calc
      _ = (P.map (Preorder.frestrictLe 0)).map e := (Measure.map_map e.measurable (measurable_frestrictLe 0)).symm
      _ = ν 0 := by rw [prefLaw,Measure.map_map e.measurable e.symm.measurable];simp
  | succ k ih =>
    apply Measure.ext_of_singleton
    intro y
    have joint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => E) (μ₀ := (ν 0 : Measure E)) (κ := κ) (a := k)
    let t := (univ : Set (Finset.Iic k → E)) ×ˢ ({y} : Set E)
    have same := congrArg (fun N : Measure ((Finset.Iic k → E) × E) => N t) joint
    change ((P.map (frestrictLe k)) ⊗ₘ κ k) (univ ×ˢ {y}) = (P.map _) (univ ×ˢ {y}) at same
    rw [Measure.compProd_apply_prod .univ (measurableSet_singleton y),setLIntegral_univ,
      Measure.map_apply (by fun_prop) (.prod .univ (measurableSet_singleton y))] at same
    rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton y),step]
    change P {ω | ω (k+1) ∈ ({y} : Set E)} = _
    calc
      _ = ∫⁻ h, κ k h {y} ∂P.map (frestrictLe k) := by simpa [Set.preimage,Set.setOf_and] using same.symm
      _ = ∫⁻ ω, (Q k (ω k) : Measure E) {y} ∂P := lintegral_map (measurable_of_countable _) (measurable_frestrictLe k)
      _ = ∫⁻ x, (Q k x : Measure E) {y} ∂(ν k : Measure E) := by
        change P.map (fun ω => ω k) = (ν k : Measure E) at ih
        rw [←ih,lintegral_map (measurable_of_countable _) (measurable_pi_apply _)]
      _ = _ := by rw [lintegral_countable'];simp_rw [mul_comm]

/-- A summable bound on the actual marginal failure probabilities makes the
predictable compensator finite almost surely. Lévy's martingale theorem then
gives almost sure eventual success. -/
theorem countable_epoch_martingale_minimizers (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (M : Set E) (ε : ℕ → ℝ) (sum : Summable ε)
    (bound : ∀ k, (P.map (fun ω => ω (k+1))).real Mᶜ ≤ ε k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω k ∈ M := by
  classical
  let ℱ := Filtration.piLE (X := fun _ : ℕ => E)
  let bad (k : ℕ) := {ω : ℕ → E | ω k ∈ Mᶜ}
  have meas : MeasurableSet Mᶜ := Mᶜ.to_countable.measurableSet
  have adapt k : MeasurableSet[ℱ k] (bad k) := by
    rw [show ℱ k = _ from Filtration.piLE_eq_comap_frestrictLe k]
    exact ⟨(fun h : Finset.Iic k → E => h ⟨k,Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' Mᶜ,
      (measurable_pi_apply _) meas,rfl⟩
  let g k := P[(bad (k+1)).indicator (1 : (ℕ → E) → ℝ) | ℱ k]
  have gn k : 0 ≤ᵐ[P] g k := condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have gm k : AEMeasurable (fun ω => ENNReal.ofReal (g k ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_condExp.aemeasurable)
  have mass k : ∫ gk, g k gk ∂P = (P.map (fun ω => ω (k+1))).real Mᶜ := by
    dsimp only [g];rw [integral_condExp (ℱ.le k),integral_indicator (ℱ.le _ _ (adapt _))]
    change (∫ _ in bad (k+1), (1 : ℝ) ∂P) = _
    rw [setIntegral_one_eq_measureReal,
      Measure.real,Measure.real,Measure.map_apply (measurable_pi_apply _) meas]
    rfl
  have finite : (∫⁻ ω, ∑' k, ENNReal.ofReal (g k ω) ∂P) ≠ ⊤ := by
    rw [lintegral_tsum gm]
    apply ne_of_lt
    calc
      _ ≤ ∑' k, ENNReal.ofReal (ε k) := ENNReal.tsum_le_tsum (fun k => by
        rw [←ofReal_integral_eq_lintegral_ofReal integrable_condExp (gn k),mass]
        exact ENNReal.ofReal_le_ofReal (bound k))
      _ < ⊤ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg.trans (bound k)) sum];exact ENNReal.ofReal_lt_top
  have af := ae_lt_top' (AEMeasurable.ennreal_tsum gm) finite
  filter_upwards [af,ae_all_iff.mpr gn,MeasureTheory.ae_mem_limsup_atTop_iff P adapt] with ω hfin hn hlevy
  have sg : Summable (fun k => g k ω) := (ENNReal.summable_toReal hfin.ne).congr
    (fun k => ENNReal.toReal_ofReal (hn k))
  by_contra h
  have badOften : ∃ᶠ k in atTop, ω ∈ bad k := by simpa [Filter.Frequently,bad] using h
  have tends := hlevy.mp (mem_limsup_iff_frequently_mem.mpr badOften)
  obtain ⟨n,hn'⟩ := (tends.eventually_gt_atTop (∑' k, g k ω)).exists
  exact (not_lt_of_ge (sg.sum_le_tsum (Finset.range n) (fun k _ => hn k))) hn'
end ProSto.Markov
