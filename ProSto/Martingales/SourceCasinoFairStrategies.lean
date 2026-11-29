import ProSto.Martingales.SourceDiscreteTransformFormula
import ProSto.Martingales.SimpleWalkNaturalFiltration
import ProSto.Martingales.SimpleWalkConditionalMean
import ProSto.Martingales.DoobStoppingFullSourceTheorem

/-! Fair betting with two outcomes and the actual finite game history. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem source_casino_win_probability (r : ℝ) (hr : 1 < r) (Z : Ω → ℝ)
    (hz : Measurable Z) (hs : ∀ᵐ ω ∂P, Z ω = -1 ∨ Z ω = r) (hmean : ∫ ω, Z ω ∂P = 0) :
    P.real {ω | Z ω = r} = 1/(r+1) ∧ P.real {ω | Z ω = r} = 1-P.real {ω | Z ω = -1} := by
  classical
  let A := {ω | Z ω = r}
  have ham : MeasurableSet A := measurableSet_eq_fun hz measurable_const
  have he : Z =ᵐ[P] fun ω => (r+1)*A.indicator (fun _ => (1:ℝ)) ω - 1 := by
    filter_upwards [hs] with ω hw
    rcases hw with h|h
    · simp [A,h,show (-1:ℝ)≠r by linarith]
    · simp [A,h]
  have hI := (integrable_const (1:ℝ) (μ:=P)).indicator ham
  have h := integral_congr_ae he
  rw [hmean, integral_sub (hI.const_mul _) (integrable_const _), integral_const_mul,
    show (∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂P) = P.real A from integral_indicator_one ham,integral_const,probReal_univ,one_smul] at h
  have hcompl : {ω | Z ω = -1} =ᵐ[P] Aᶜ := by
    filter_upwards [hs] with ω hw
    rcases hw with h|h <;> simp [A,h,show (-1:ℝ) ≠ r by linarith,show r ≠ -1 by linarith]
  have hc := measureReal_congr hcompl
  rw [measureReal_compl ham] at hc
  change P.real A = 1/(r+1) ∧ P.real A = 1-P.real {ω | Z ω = -1}
  simp only [probReal_univ] at hc
  exact ⟨(eq_div_iff (by linarith : r+1 ≠ 0)).mpr (by linarith),by linarith⟩

omit [IsProbabilityMeasure P] in
private theorem casino_history_bound (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n))
    (r : ℝ) (hs : ∀ n, ∀ᵐ ω ∂P, Z n ω = -1 ∨ Z n ω = r)
    (n : ℕ) (A : Ω → ℝ) (ha : Measurable[simpleWalkIncrementFiltration Z hm n] A) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖A ω‖ ≤ C := by
  classical
  let past := simpleWalkIncrementHistory Z n
  obtain ⟨f,_,he⟩ := Measurable.exists_eq_measurable_comp (mY := borel (Fin n → ℝ)) (f := past) ha
  let path := fun (bits : Fin n → Bool) i => if bits i then r else (-1:ℝ)
  refine ⟨∑ bits : Fin n → Bool, ‖f (path bits)‖,?_⟩
  filter_upwards [ae_all_iff.mpr hs] with ω hw
  let b : Fin n → Bool := fun i => decide (Z i ω = r)
  have hb : past ω = path b := by
    funext i
    change Z i ω = if decide (Z i ω = r) then r else -1
    by_cases h : Z i ω = r
    · simp [h]
    · simp [(hw i).resolve_right h]
  rw [congrFun he ω,Function.comp_apply,hb]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (f (path j))) (Finset.mem_univ b)

theorem source_casino_fair_strategy (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n))
    (r : ℝ) (hr : 1 < r) (hs : ∀ n, ∀ᵐ ω ∂P, Z n ω = -1 ∨ Z n ω = r)
    (hind : iIndepFun Z P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (H : ℕ → Ω → ℝ) (hp : IsStronglyPredictable (simpleWalkIncrementFiltration Z hm) H) :
    let X := simpleWalkPath Z
    let F := simpleWalkIncrementFiltration Z hm
    let M := discreteTransform H X
    Filtration.natural X (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable) = F ∧
    (∀ n, StronglyMeasurable[F n] (H (n+1)) ∧ Measurable[F n] (X n)) ∧
    (∀ n ω, M n ω = ∑ k ∈ Finset.range n, H (k+1) ω * Z k ω) ∧
    (∀ n ω, M (n+1) ω-M n ω = H (n+1) ω*Z n ω) ∧ Martingale M F P ∧
    (∀ n, Integrable (M n) P ∧ (∫ ω, M n ω ∂P) = 0) ∧
    (∀ T : Ω → WithTop ℕ, IsStoppingTime F T → (∃ N : ℕ, ∀ᵐ ω ∂P, T ω ≤ N) →
      Integrable (stoppedValue M T) P ∧ (∫ ω, stoppedValue M T ω ∂P) = 0) := by
  intro X F M
  have hx := simpleWalkPath_stronglyAdapted Z hm
  have hF := simpleWalk_naturalFiltration_eq_incrementFiltration Z hm
  have hsum (n : ℕ) (ω : Ω) := source_discrete_transform_weighted_steps H X Z
    (fun n ω => by simp [X,simpleWalkPath,Finset.sum_range_succ]) n ω
  have hstep (n : ℕ) : M (n+1)-M n = fun ω => H (n+1) ω * Z n ω := by
    funext ω
    have h := (source_discrete_transform_formula H X).2.2 n ω
    rw [show X (n+1) ω-X n ω=Z n ω from congrFun (simpleWalkPath_increment Z n) ω] at h
    exact h
  have hiZ (n : ℕ) : Integrable (Z n) P := by
    apply Integrable.of_bound (hm n).aestronglyMeasurable r
    filter_upwards [hs n] with ω hw
    rcases hw with h|h <;> simp [h, Real.norm_eq_abs, abs_of_pos (by linarith : 0<r)] <;> linarith
  have hi (n : ℕ) : Integrable (fun ω => H (n+1) ω*Z n ω) P := by
    obtain ⟨C,hb⟩ := casino_history_bound P Z hm r hs n (H (n+1)) (hp.measurable_add_one n).measurable
    exact (hiZ n).bdd_mul ((hp.measurable_add_one n).mono (F.le n)).aestronglyMeasurable hb
  have hM : Martingale M F P := by
    apply martingale_of_condExp_sub_eq_zero_nat
    · intro k
      exact (discreteTransform_adapted F H X (fun j => (hp.stronglyAdapted j).measurable)
        (fun j => (hx j).measurable) k).stronglyMeasurable
    · intro n
      have he : M n = fun ω => ∑ k ∈ Finset.range n, H (k+1) ω*Z k ω := funext (hsum n)
      rw [he]
      exact integrable_finsetSum _ fun k _ => hi k
    · intro n
      rw [hstep]
      have he := condExp_mul_of_stronglyMeasurable_left (hp.measurable_add_one n) (hi n) (hiZ n)
      have hc := simple_walk_independent_increment_condExp_eq_zero P (F n) (F.le n) (Z n)
        (hm n) (simpleWalkIncrement_independent_past P Z hm hind n) (hmean n)
      filter_upwards [he,hc] with ω he hc
      change P[Z n | F n] ω = 0 at hc
      change P[H (n+1)*Z n | F n] ω = H (n+1) ω*P[Z n | F n] ω at he
      rw [hc,mul_zero] at he
      exact he
  have hz : M 0 = 0 := funext ((source_discrete_transform_formula H X).1)
  refine ⟨hF,fun n => ⟨hp.measurable_add_one n,(hx n).measurable⟩,hsum,fun n => congrFun (hstep n),hM,?_,?_⟩
  · intro n
    have he := hM.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    exact ⟨hM.integrable _,by simpa [hz] using he.symm⟩
  · intro T ht hb
    have he := ((doobStopping_full_source_theorem P F M T ht).1 hM).2.2 (Or.inl hb)
    simpa [hz] using he

theorem source_casino_payoff_branches (Z H : ℕ → Ω → ℝ) (r : ℝ)
    (hs : ∀ k, ∀ᵐ ω ∂P, Z k ω = -1 ∨ Z k ω = r) :
    let M := discreteTransform H (simpleWalkPath Z)
    ∀ᵐ ω ∂P, ∀ k, (Z k ω = -1 ∧ M (k+1) ω-M k ω = -H (k+1) ω) ∨
      (Z k ω = r ∧ M (k+1) ω-M k ω = r*H (k+1) ω) := by
  intro M
  filter_upwards [ae_all_iff.mpr hs] with ω hw
  intro k
  have he := (source_discrete_transform_formula H (simpleWalkPath Z)).2.2 k ω
  rw [show simpleWalkPath Z (k+1) ω-simpleWalkPath Z k ω=Z k ω from congrFun (simpleWalkPath_increment Z k) ω] at he
  rcases hw k with h|h
  · exact Or.inl ⟨h,by simpa [M,h] using he⟩
  · exact Or.inr ⟨h,by simpa [M,h,mul_comm] using he⟩

omit P [IsProbabilityMeasure P] in
theorem source_casino_exit_event (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (ha : Adapted F M) (C : Set ℝ) (hC : MeasurableSet C) (T : Ω → WithTop ℕ) :
    IsStoppingTime F (hittingAfter M C 0) ∧
    (IsStoppingTime F T ↔ ∀ n : ℕ, MeasurableSet[F n] {ω | T ω = n}) ∧
    (∀ (ω : Ω) (n : ℕ), T ω = (n : WithTop ℕ) → stoppedValue M T ω = M n ω) :=
  ⟨ha.isStoppingTime_hittingAfter hC,
   ⟨fun h n => h.measurableSet_eq n,isStoppingTime_of_measurableSet_eq⟩,
   fun ω n hn => by rw [stoppedValue,hn,Nat.cast_withTop,WithTop.untopA_eq_untop WithTop.coe_ne_top]; rfl⟩

end ProSto.Martingales
