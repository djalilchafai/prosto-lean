import ProSto.Martingales.SourceStoppedUniformIntegrability
import ProSto.Martingales.ClosedMartingaleConvergenceImplications
import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import ProSto.Martingales.WaldStoppedBracket
import ProSto.Martingales.SourceDiscreteTransformFormula
import Mathlib.Probability.Martingale.Centering

/-! Two ordered stopping times in the discrete Doob theorem. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℕ m} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem ui_sub {Y Z : ℕ → Ω → ℝ} (hy : UniformIntegrable Y 1 P)
    (hz : UniformIntegrable Z 1 P) : UniformIntegrable (Y-Z) 1 P := by
  obtain ⟨C,hc⟩ := hy.2
  obtain ⟨D,hd⟩ := hz.2
  exact ⟨hy.1.sub hz.1 le_rfl,C+D,fun n => (eLpNorm_sub_le le_rfl).trans
    (by simpa using add_le_add (hc n) (hd n))⟩

/-- A uniformly integrable discrete submartingale stays uniformly integrable
after stopping. Its increasing predictable part has an integrable supremum. -/
theorem source_stopped_submartingale_ui (h : Submartingale X F P) (hx : UniformIntegrable X 1 P)
    (S : Ω → WithTop ℕ) (hS : IsStoppingTime F S) : UniformIntegrable (stoppedProcess X S) 1 P := by
  let A := predictablePart X F P
  let M := martingalePart X F P
  have hm : Martingale M F P := martingale_martingalePart h.stronglyAdapted h.integrable
  have hsum : M + A = X := martingalePart_add_predictablePart F P X
  have hi (n : ℕ) : Integrable (A n) P := by
    have he : A n = X n - M n := by rw [←hsum]; ext ω; simp
    exact he ▸ (h.integrable n).sub (hm.integrable n)
  have hmA (n : ℕ) : Measurable (A n) := ((stronglyAdapted_predictablePart' n).mono (F.le n)).measurable
  obtain ⟨C,hC⟩ := closedMartingale_abs_integrals_bddAbove_of_uniformIntegrable P X h.integrable hx
  have bound (n : ℕ) : (∫ ω, A n ω ∂P) ≤ C - ∫ ω, M 0 ω ∂P := by
    have he := hm.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    have htotal : (∫ ω, M n ω ∂P) + (∫ ω, A n ω ∂P) = ∫ ω, X n ω ∂P := by
      rw [←integral_add (hm.integrable n) (hi n)]
      exact integral_congr_ae (ae_of_all _ fun ω => congrFun (congrFun hsum n) ω)
    have hup := (integral_mono (h.integrable n) (h.integrable n).abs (fun ω => le_abs_self _)).trans
      (hC (Set.mem_range_self n))
    linarith
  let D := fun ω => ⨆ n, ENNReal.ofReal (A n ω)
  have hD : Measurable D := Measurable.iSup (fun n => ENNReal.measurable_ofReal.comp (hmA n))
  have hfin : (∫⁻ ω, D ω ∂P) ≠ ⊤ := by
    change (∫⁻ ω, ⨆ n, ENNReal.ofReal (A n ω) ∂P) ≠ ⊤
    rw [lintegral_iSup' (f := fun n ω => ENNReal.ofReal (A n ω)) (fun n => (ENNReal.measurable_ofReal.comp (hmA n)).aemeasurable)
      (h.monotone_predictablePart.mono fun _ hω => ENNReal.ofReal_mono.comp hω)]
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (hi n) (h.predictablePart_nonneg.mono fun _ hω => hω n)]
    exact ENNReal.ofReal_le_ofReal (bound n)
  have hDint := integrable_toReal_of_lintegral_ne_top hD.aemeasurable hfin
  have hdom : ∀ᵐ ω ∂P, ∀ n, ‖A n ω‖ ≤ (D ω).toReal := by
    filter_upwards [ae_lt_top hD hfin,h.predictablePart_nonneg] with ω hω hp n
    rw [Real.norm_eq_abs,abs_of_nonneg (hp n)]
    exact (ENNReal.toReal_ofReal (hp n)) ▸ ENNReal.toReal_mono hω.ne
      (le_iSup (fun i => ENNReal.ofReal (A i ω)) n)
  have hau := source_uniformIntegrable_of_integrable_dominator P A (fun n => (hi n).1)
    _ hDint (fun n => hdom.mono fun _ hω => hω n)
  have hsu := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess A S)
    (fun n => (integrable_stoppedProcess hS hi n).1) _ hDint
    (fun n => hdom.mono fun ω hω => hω (min (n : WithTop ℕ) (S ω)).untopA)
  have hmu : UniformIntegrable M 1 P := ui_sub hx hau
  have hms := (source_stopped_martingale_ui P F M hm S hS hmu).2
  have hn : UniformIntegrable (-(stoppedProcess A S)) 1 P := by
    obtain ⟨C,hC⟩ := hsu.2
    exact ⟨hsu.1.neg,C,fun n => by simpa using hC n⟩
  have he := ui_sub hms hn
  rw [sub_neg_eq_add,←stoppedProcess_add,hsum] at he
  exact he


private theorem submartingale_order_of_stopped_ui (h : Submartingale X F P)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime F S) (hT : IsStoppingTime F T)
    (hst : ∀ᵐ ω ∂P, S ω ≤ T ω) (hf : ∀ᵐ ω ∂P, T ω ≠ ⊤)
    (hu : UniformIntegrable (stoppedProcess X T) 1 P) :
    Integrable (stoppedValue X S) P ∧ Integrable (stoppedValue X T) P ∧
      (∫ ω, stoppedValue X S ω ∂P) ≤ ∫ ω, stoppedValue X T ω ∂P := by
  let Y := stoppedProcess X T
  have hy : Submartingale Y F P := h.stoppedProcess hT
  have hsfin : ∀ᵐ ω ∂P, S ω ≠ ⊤ := by
    filter_upwards [hst,hf] with ω hω hfin using ne_top_of_le_ne_top hfin hω
  have hterminal : stoppedValue Y S =ᵐ[P] stoppedValue X S := by
    filter_upwards [hst,hsfin] with ω hω hsω
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hsω
    change Y (S ω).untopA ω = X (S ω).untopA ω
    rw [←hk]
    exact stoppedProcess_eq_of_le (u := X) (i := k) (hk ▸ hω)
  have hsamp := source_stopping_uniformIntegrable_limit P Y S hsfin
    (source_stopped_submartingale_ui hy hu S hS)
  have hend := source_stopping_uniformIntegrable_limit P X T hf hu
  refine ⟨hsamp.1.congr hterminal,hend.1,?_⟩
  rw [←integral_congr_ae hterminal]
  apply le_of_tendsto_of_tendsto' hsamp.2.2 hend.2.2
  intro n
  exact hy.expected_stoppedValue_mono ((isStoppingTime_const F n).min hS)
    (isStoppingTime_const F n) (fun _ => min_le_left _ _) (fun _ => le_rfl)

theorem source_two_stop_optional_order (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime F S) (hT : IsStoppingTime F T) (hst : ∀ᵐ ω ∂P, S ω ≤ T ω)
    (ha : SourceDoobStoppingAlternative P F X T) :
    (Submartingale X F P → Integrable (stoppedValue X S) P ∧ Integrable (stoppedValue X T) P ∧
      (∫ ω, stoppedValue X S ω ∂P) ≤ ∫ ω, stoppedValue X T ω ∂P) ∧
    (Supermartingale X F P → Integrable (stoppedValue X S) P ∧ Integrable (stoppedValue X T) P ∧
      (∫ ω, stoppedValue X T ω ∂P) ≤ ∫ ω, stoppedValue X S ω ∂P) ∧
    (Martingale X F P → (∫ ω, stoppedValue X S ω ∂P) = ∫ ω, stoppedValue X T ω ∂P) := by
  have prep (hi : ∀ n, Integrable (X n) P) (hm : StronglyAdapted F X) :=
    source_stopping_alternatives_ae_finite_uniformIntegrable P F X hi
      (fun n => ((hm n).mono (F.le n)).measurable) T hT ha
  have sub (h : Submartingale X F P) := submartingale_order_of_stopped_ui h S T hS hT hst
    (prep h.integrable h.stronglyAdapted).1 (prep h.integrable h.stronglyAdapted).2
  have sup (h : Supermartingale X F P) : Integrable (stoppedValue X S) P ∧
      Integrable (stoppedValue X T) P ∧ (∫ ω, stoppedValue X T ω ∂P) ≤ ∫ ω, stoppedValue X S ω ∂P := by
    obtain ⟨hf,hu⟩ := prep h.integrable h.stronglyAdapted
    obtain ⟨C,hC⟩ := hu.2
    have hn : UniformIntegrable (stoppedProcess (-X) T) 1 P :=
      ⟨hu.1.neg,C,fun n => by simpa using hC n⟩
    obtain ⟨hs,ht,he⟩ := submartingale_order_of_stopped_ui h.neg S T hS hT hst hf hn
    refine ⟨by simpa using hs.neg,by simpa using ht.neg,?_⟩
    change (∫ ω, -stoppedValue X S ω ∂P) ≤ ∫ ω, -stoppedValue X T ω ∂P at he
    simpa only [integral_neg,neg_le_neg_iff] using he
  exact ⟨sub,sup,fun h => le_antisymm (sub h.submartingale).2.2 (sup h.supermartingale).2.2⟩

theorem source_two_stop_transform (X : ℕ → Ω → ℝ) (S T : Ω → WithTop ℕ)
    (hS : IsStoppingTime F S) (hT : IsStoppingTime F T) (hst : ∀ᵐ ω ∂P, S ω ≤ T ω) :
    let H := fun (n : ℕ) => {ω | S ω < n ∧ (n : WithTop ℕ) ≤ T ω}.indicator (fun _ => (1 : ℝ))
    (∀ k, Measurable[F k] (H (k+1))) ∧
    (∀ᵐ ω ∂P, ∀ k : ℕ, H (k+1) ω =
      {w | S w ≤ k}.indicator (fun _ => (1 : ℝ)) ω -
      {w | T w ≤ k}.indicator (fun _ => (1 : ℝ)) ω ∧ 0 ≤ H (k+1) ω) ∧
    ∀ N : ℕ, (∀ᵐ ω ∂P, T ω ≤ N) →
      (stoppedValue X T - stoppedValue X S) =ᵐ[P] discreteTransform H X N := by
  classical
  intro H
  have lp (r : WithTop ℕ) (k : ℕ) : (r < ((k+1 : ℕ) : WithTop ℕ)) ↔ r ≤ k := by
    cases r with
    | top => simp
    | coe r => simp only [Nat.cast_withTop,WithTop.coe_lt_coe,WithTop.coe_le_coe,Nat.lt_succ_iff]
  have hp (r : WithTop ℕ) (k : ℕ) : (((k+1 : ℕ) : WithTop ℕ) ≤ r) ↔ ¬r ≤ k :=
    (not_lt (a:=r) (b:=((k+1:ℕ):WithTop ℕ))).symm.trans (not_congr (lp r k))
  have he (k : ℕ) : H (k+1) = {w | S w ≤ k ∧ ¬T w ≤ k}.indicator (fun _ => (1 : ℝ)) := by
    ext ω; simp only [H,indicator_apply,mem_ofPred_eq,lp,hp]
  refine ⟨fun k => he k ▸ measurable_const.indicator ((hS k).inter (hT k).compl),?_,?_⟩
  · filter_upwards [hst] with ω hω k
    rw [he]
    by_cases ha : S ω ≤ k <;> by_cases hb : T ω ≤ k
    · simp [ha,hb]
    · simp [ha,hb,lt_of_not_ge hb]
    · exact (ha (hω.trans hb)).elim
    · simp [ha,hb]
  · intro N hb
    filter_upwards [hst,hb] with ω hω hN
    have path (n : ℕ) : stoppedProcess X T n ω - stoppedProcess X S n ω = discreteTransform H X n ω := by
      induction n with
      | zero => simp [stoppedProcess,discreteTransform]
      | succ n ih =>
        have ht := wald_stopped_increment X T n ω
        have hs := wald_stopped_increment X S n ω
        have hh := (source_discrete_transform_formula H X).2.2 n ω
        rw [he] at hh
        by_cases ha : S ω ≤ n <;> by_cases hb : T ω ≤ n
        · simp [not_lt.mpr ha,not_lt.mpr hb,ha] at ht hs hh; linarith
        · simp [not_lt.mpr ha,lt_of_not_ge hb,ha] at ht hs hh; linarith
        · exact (ha (hω.trans hb)).elim
        · simp [lt_of_not_ge ha,lt_of_not_ge hb,ha] at ht hs hh; linarith
    simpa only [Pi.sub_apply,stoppedProcess_eq_of_ge (u:=X) (i:=N) hN,
      stoppedProcess_eq_of_ge (u:=X) (i:=N) (hω.trans hN),stoppedValue] using path N

end ProSto.Martingales
