import ProSto.Martingales.SnellSourceTheorem
import ProSto.Martingales.SourceCenteredOrthogonalIncrements

/-! Pointwise increment and expected-payoff calculations at the original
first contact of the finite-horizon Snell envelope. -/
open MeasureTheory Set
noncomputable section

namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_snell_contact_increment (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ha : ∀ n, n ≤ N → StronglyMeasurable[F n] (X n))
    (hi : ∀ n, n ≤ N → Integrable (X n) P) :
    let Y := snellBackwardValue P F X N
    let T := snellFirstContactTime P F X N
    let S := fun n ω => Y (min n (T ω)) ω
    (∀ n, n ≤ N → Measurable[F n] (Y n - X n)) ∧
    (∀ ω, T ω ≤ N ∧ (Y (T ω) ω - X (T ω) ω = 0) ∧
      ∀ n, n < T ω → Y n ω - X n ω ≠ 0) ∧
    (∀ n, MeasurableSet[F n] {ω | T ω ≤ n}) ∧ Martingale S F P ∧
    ∀ n, let A := {ω | n+1 ≤ T ω}
         A = {ω | T ω ≤ n}ᶜ ∧ MeasurableSet[F n] A ∧
         (∀ ω, ω ∉ A → S (n+1) ω = Y (T ω) ω ∧ S n ω = Y (T ω) ω ∧
           S (n+1) ω - S n ω = 0) ∧
         (∀ ω, ω ∈ A → X n ω < Y n ω ∧ Y n ω = P[Y (n+1) | F n] ω) ∧
         (S (n+1) - S n) = A.indicator (Y (n+1) - Y n) ∧
         A.indicator (Y (n+1) - Y n) = A.indicator (Y (n+1) - P[Y (n+1) | F n]) ∧
         P[S (n+1) - S n | F n] =ᵐ[P] 0 := by
  classical
  intro Y T S
  have h := snell_full_source_theorem P F X N ha hi
  have hc := h.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.1
  have hm : Martingale S F P := h.2.2.2.2.2.2.2.1
  refine ⟨fun n hn => (h.2.2.1.stronglyAdapted n).measurable.sub (ha n hn).measurable,
    fun ω => ⟨(hc ω).1, sub_eq_zero.mpr (hc ω).2.1,
      fun n hn => sub_ne_zero.mpr ((hc ω).2.2 n hn)⟩, hs, hm, ?_⟩
  intro n A
  have hset : A = {ω | T ω ≤ n}ᶜ := by ext ω; exact Nat.succ_le_iff.trans not_le.symm
  have cont (ω) (hw : ω ∈ A) : X n ω < Y n ω ∧ Y n ω = P[Y (n+1) | F n] ω := by
    have hn : n < T ω := hw
    have hnN := hn.trans_le (hc ω).1
    have hlt := lt_of_le_of_ne (h.2.2.2.1 n hnN.le ω) ((hc ω).2.2 n hn).symm
    have hr : Y n ω = max (X n ω) (P[Y (n+1) | F n] ω) :=
      congrFun (snellBackwardValue_eq_before P F X N n hnN) ω
    refine ⟨hlt, ?_⟩
    rcases le_total (X n ω) (P[Y (n+1) | F n] ω) with he | he
    · exact hr.trans (max_eq_right he)
    · exact (hlt.ne' (hr.trans (max_eq_left he))).elim
  refine ⟨hset, hset ▸ (hs n).compl, ?_, cont, ?_, ?_,
    ((source_martingale_centered_increments P F S).mp hm).2 n⟩
  · intro ω hw
    have ht : T ω ≤ n := Nat.le_of_lt_succ (lt_of_not_ge hw)
    simp [S,min_eq_right ht,min_eq_right (ht.trans n.le_succ)]
  · funext ω
    by_cases hw : ω ∈ A
    · have hn : n+1 ≤ T ω := hw
      simp [S,hw,min_eq_left hn,min_eq_left (n.le_succ.trans hn)]
    · have ht : T ω ≤ n := Nat.le_of_lt_succ (lt_of_not_ge hw)
      simp [S,hw,min_eq_right ht,min_eq_right (ht.trans n.le_succ)]
  · funext ω
    by_cases hw : ω ∈ A
    · simp [hw,(cont ω hw).2]
    · simp [hw]

theorem source_snell_stopped_payoff_comparison (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ha : ∀ n, n ≤ N → StronglyMeasurable[F n] (X n))
    (hi : ∀ n, n ≤ N → Integrable (X n) P) :
    let Y := snellBackwardValue P F X N
    let T := snellFirstContactTime P F X N
    (∀ ω, X (T ω) ω = Y (T ω) ω) ∧
    (∫ ω, X (T ω) ω ∂P) = (∫ ω, Y (T ω) ω ∂P) ∧
    (∫ ω, Y (T ω) ω ∂P) = (∫ ω, Y 0 ω ∂P) ∧
    ∀ U : Ω → ℕ, (∀ n, MeasurableSet[F n] {ω | U ω ≤ n}) → (∀ ω, U ω ≤ N) →
      (∫ ω, X (U ω) ω ∂P) ≤ (∫ ω, Y (U ω) ω ∂P) ∧
      (∫ ω, Y (U ω) ω ∂P) ≤ (∫ ω, Y 0 ω ∂P) ∧
      (∫ ω, X (U ω) ω ∂P) ≤ (∫ ω, Y 0 ω ∂P) := by
  intro Y T
  have h := snell_full_source_theorem P F X N ha hi
  have hc (ω) : X (T ω) ω = Y (T ω) ω := (h.2.2.2.2.2.1 ω).2.1.symm
  have ec := integral_congr_ae (ae_of_all P hc)
  have e0 := (snell_first_contact_optimal P F X N ha hi).1
  refine ⟨hc,ec,ec.symm.trans e0,?_⟩
  intro U hs hb
  have hx := (snell_first_contact_optimal P F X N ha hi).2.2 U hs hb
  have hY : Supermartingale Y F P := h.2.2.1
  have hy := (snell_first_contact_optimal P F Y N
    (fun n _ => hY.stronglyAdapted n) (fun n _ => hY.integrable n)).2.2 U hs hb
  let τ : Ω → WithTop ℕ := fun ω => U ω
  have hτ : IsStoppingTime F τ := by
    intro n
    simpa only [τ,Nat.cast_withTop,WithTop.coe_le_coe] using hs n
  have hbτ (ω) : τ ω ≤ (N : WithTop ℕ) := WithTop.coe_le_coe.mpr (hb ω)
  have hzero := isStoppingTime_const F 0
  have ho := hY.neg.expected_stoppedValue_mono hzero hτ (fun _ => bot_le) hbτ
  change (∫ ω, -(Y 0 ω) ∂P) ≤ (∫ ω, -(Y ((U ω : WithTop ℕ).untopA) ω) ∂P) at ho
  have hu (ω) : (U ω : WithTop ℕ).untopA = U ω := WithTop.untopD_coe _ _
  simp only [hu,integral_neg,neg_le_neg_iff] at ho
  have hm := integral_mono_ae hx.1 hy.1 (ae_of_all _ (fun ω => h.2.2.2.1 _ (hb ω) ω))
  exact ⟨hm,ho,hm.trans ho⟩

end ProSto.Martingales
