import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import Mathlib.Probability.Process.HittingTime

/-! First boundary hit for an integer-valued martingale with nearest-neighbor steps. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Martingales

private theorem interval_exit_before_hit {Ω : Type*} (Z : ℕ → Ω → ℤ) (a b : ℤ) (ω : Ω)
    (h0 : a ≤ Z 0 ω ∧ Z 0 ω ≤ b)
    (hs : ∀ n, Z (n+1) ω - Z n ω ∈ ({-1,0,1} : Set ℤ)) :
    let X := fun n ω => (Z n ω : ℝ)
    let T := hittingAfter X ({(a : ℝ),(b : ℝ)} : Set ℝ) 0
    ∀ n : ℕ, (n : WithTop ℕ) ≤ T ω → a ≤ Z n ω ∧ Z n ω ≤ b := by
  intro X T n
  induction n with
  | zero => exact fun _ => h0
  | succ n ih =>
    intro hn
    have lt : (n : WithTop ℕ) < T ω := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
    obtain ⟨hl,hu⟩ := ih lt.le
    have hnmem : X n ω ∉ ({(a : ℝ),(b : ℝ)} : Set ℝ) :=
      fun h => lt.not_ge (hittingAfter_le_of_mem (Nat.zero_le n) h)
    have ha : Z n ω ≠ a := fun he => hnmem (by simp [X,he])
    have hb : Z n ω ≠ b := fun he => hnmem (by simp [X,he])
    have step := hs n
    simp only [mem_insert_iff,mem_singleton_iff] at step
    omega

theorem source_nearest_neighbor_interval_exit {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (Z : ℕ → Ω → ℤ) (a b : ℤ) (hab : a < b)
    (hM : Martingale (fun n ω => (Z n ω : ℝ)) F P)
    (h0 : ∀ᵐ ω ∂P, a ≤ Z 0 ω ∧ Z 0 ω ≤ b)
    (hs : ∀ n, ∀ᵐ ω ∂P, Z (n+1) ω - Z n ω ∈ ({-1,0,1} : Set ℤ)) :
    let X := fun n ω => (Z n ω : ℝ)
    let T := hittingAfter X ({(a : ℝ),(b : ℝ)} : Set ℝ) 0
    let Y := stoppedValue X T
    let x := ∫ ω, X 0 ω ∂P
    let A := {ω | Y ω = a}
    let B := {ω | Y ω = b}
    IsStoppingTime F T ∧
      (∀ᵐ ω ∂P, ∀ n, stoppedProcess X T n ω ∈ Icc (a : ℝ) b) ∧
      UniformIntegrable (stoppedProcess X T) 1 P ∧
      ((∀ᵐ ω ∂P, T ω ≠ ⊤) → Integrable Y P ∧ (∀ᵐ ω ∂P, ω ∈ A ∨ ω ∈ B) ∧
        x = ∫ ω, Y ω ∂P ∧ x = a * P.real A + b * P.real B ∧
        P.real A + P.real B = 1 ∧
        P.real A = (b-x)/(b-a) ∧ P.real B = (x-a)/(b-a)) := by
  classical
  intro X T Y x A B
  have hT : IsStoppingTime F T := hM.stronglyAdapted.adapted.isStoppingTime_hittingAfter (by measurability)
  have bd : ∀ᵐ ω ∂P, ∀ n, stoppedProcess X T n ω ∈ Icc (a : ℝ) b := by
    filter_upwards [h0,ae_all_iff.mpr hs] with ω hi hd n
    by_cases hn : (n : WithTop ℕ) ≤ T ω
    · rw [stoppedProcess_eq_of_le (u := X) (i := n) hn]
      obtain ⟨hl,hu⟩ := interval_exit_before_hit Z a b ω hi hd n hn
      change (Z n ω : ℝ) ∈ Icc (a : ℝ) b
      exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
    · have hf : T ω ≠ ⊤ := fun h => hn (h ▸ le_top)
      rw [stoppedProcess_eq_of_ge (u := X) (i := n) (le_of_not_ge hn)]
      have hh := hittingAfter_mem_set_of_ne_top hf
      change X (T ω).untopA ω ∈ ({(a : ℝ),(b : ℝ)} : Set ℝ) at hh
      change X (T ω).untopA ω ∈ Icc (a : ℝ) b
      have hle : (a : ℝ) ≤ b := by exact_mod_cast hab.le
      rcases hh with he|he
      · rw [he]; exact ⟨le_rfl,hle⟩
      · rw [show X (T ω).untopA ω = b from he]; exact ⟨hle,le_rfl⟩
  have hui := source_uniformIntegrable_of_integrable_dominator P (stoppedProcess X T)
    (fun n => (integrable_stoppedProcess hT hM.integrable n).aestronglyMeasurable)
    (fun _ => max (-(a : ℝ)) (b : ℝ)) (integrable_const _) (fun n => ?_)
  case refine_1 =>
    filter_upwards [bd] with ω h
    exact abs_le.mpr ⟨by linarith [(h n).1,le_max_left (-(a : ℝ)) (b : ℝ)],
      (h n).2.trans (le_max_right _ _)⟩
  refine ⟨hT,bd,hui,fun hf => ?_⟩
  obtain ⟨hI,hE⟩ := ((doobStopping_full_source_theorem P F X T hT).1 hM).2.2
    (Or.inr (Or.inl ⟨hf,hui⟩))
  have hAB : ∀ᵐ ω ∂P, ω ∈ A ∨ ω ∈ B := hf.mono fun ω h => hittingAfter_mem_set_of_ne_top h
  have hy : Measurable Y := (measurable_stoppedValue hM.stronglyAdapted.isStronglyProgressive_of_discrete hT).mono
    hT.measurableSpace_le le_rfl
  have hA : MeasurableSet A := measurableSet_eq_fun hy measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun hy measurable_const
  have hr : (a : ℝ) ≠ b := by exact_mod_cast hab.ne
  have calcInd (c d : ℝ) :
      (∫ ω, (A.indicator (fun _ => c) ω + B.indicator (fun _ => d) ω) ∂P) = P.real A*c + P.real B*d := by
    rw [integral_add ((integrable_const c).indicator hA) ((integrable_const d).indicator hB),
      integral_indicator_const _ hA, integral_indicator_const _ hB,smul_eq_mul,smul_eq_mul]
  have hrepr (c d : ℝ) (f : ℝ → ℝ) (ha : f a=c) (hb : f b=d) :
      (fun ω => f (Y ω)) =ᵐ[P] (fun ω => A.indicator (fun _ => c) ω + B.indicator (fun _ => d) ω) := by
    filter_upwards [hAB] with ω h
    rcases h with h|h
    · have hv : Y ω = a := h
      have hn : ω ∉ B := fun hb' => hr (hv.symm.trans hb')
      simp [h,hn,hv,ha]
    · have hv : Y ω = b := h
      have hn : ω ∉ A := fun ha' => hr (ha'.symm.trans hv)
      simp [h,hn,hv,hb]
  have msum := (integral_congr_ae (hrepr 1 1 (fun _ => 1) rfl rfl)).trans (calcInd 1 1)
  have mass : P.real A + P.real B = 1 := by simpa using msum.symm
  have ex := (integral_congr_ae (hrepr a b id rfl rfl)).trans (calcInd a b)
  have mean : x = a * P.real A + b * P.real B := hE.symm.trans (by simpa [mul_comm] using ex)
  have hd : (b : ℝ)-a ≠ 0 := sub_ne_zero.mpr hr.symm
  exact ⟨hI,hAB,hE.symm,mean,mass,(eq_div_iff hd).mpr (by nlinarith [congrArg (fun t => (b : ℝ)*t) mass]),
    (eq_div_iff hd).mpr (by nlinarith [congrArg (fun t => (a : ℝ)*t) mass])⟩

end ProSto.Martingales
