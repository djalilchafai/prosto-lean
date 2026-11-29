import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.PredictableTransformMartingale

/-! A predictable two-step martingale used for the archived probability-limit
example in `ch-martingales.tex`, line 2001. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ProSto.Martingales

/-- Even-indexed innovations start excursions. At the next step the preceding
innovation is the predictable stake. Each pair therefore contributes
D₂ₖ(1+D₂ₖ₊₁), and its intermediate increment is precisely D₂ₖ. -/
theorem archived_two_step_excursion_transform {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (D n)) (hi : iIndepFun D P)
    (hI : ∀ n, Integrable (D n) P) (hmean : ∀ n, ∫ ω, D n ω ∂P = 0)
    (hb : ∀ k ω, ‖D (2*k) ω‖ ≤ 1) :
    ∃ (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ), Martingale M F P ∧
      (∀ k ω, M (2*k+1) ω = M (2*k) ω + D (2*k) ω) ∧
      (∀ k ω, M (2*(k+1)) ω = M (2*k) ω + D (2*k) ω*(1+D (2*k+1) ω)) := by
  let S := simpleWalkPath D
  let hS := simpleWalkPath_measurable D hm
  let F := Filtration.natural S (fun n => (hS n).stronglyMeasurable)
  have hmart : Martingale S F P := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := source_independent_sum_martingale P D hm hi hI 0 0 hmean
    simpa only [add_zero,mul_zero,sub_zero,S,F] using h
  let H := fun (n : ℕ) (ω : Ω) => if n < 2 ∨ n%2=1 then (1:ℝ) else D (n-2) ω
  have hpr : IsStronglyPredictable F H := by
    apply IsStronglyPredictable.of_measurable_add_one
    · simpa [H] using (stronglyMeasurable_const : StronglyMeasurable[F 0] (fun _ : Ω => (1:ℝ)))
    · intro n
      by_cases h : n+1 < 2 ∨ (n+1)%2=1
      · simpa only [H,ite_eq_left h] using (stronglyMeasurable_const : StronglyMeasurable[F n] (fun _ : Ω => (1:ℝ)))
      · have hn : 0<n := by omega
        have hr : D (n+1-2) = S n - S (n+1-2) := by
          rw [← simpleWalkPath_increment D (n+1-2),show n+1-2+1=n by omega]
          rfl
        have had := hmart.stronglyAdapted
        have hh := (had n).sub ((had (n+1-2)).mono (F.mono (by omega : n+1-2≤n)))
        simpa only [H,ite_eq_right h,hr] using hh
  have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C := by
    refine ⟨1,zero_le_one,fun n ω => ?_⟩
    by_cases h : n<2 ∨ n%2=1
    · simp only [H,ite_eq_left h,norm_one,le_refl]
    · simp only [H,ite_eq_right h]
      convert hb ((n-2)/2) ω using 1
      congr 2
      omega
  let M := discreteTransform H S
  have hM : Martingale M F P := predictable_bounded_transform_is_martingale P F H S hpr hBound hmart
  have hstep n ω : M (n+1) ω = M n ω + H (n+1) ω * D n ω := by
    change (∑ j ∈ Finset.Icc 1 (n+1), H j ω * (S j ω - S (j-1) ω)) = _
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),Nat.add_sub_cancel,
      show S (n+1) ω - S n ω = D n ω from congrFun (simpleWalkPath_increment D n) ω]
    rfl
  have hone k ω : M (2*k+1) ω = M (2*k) ω + D (2*k) ω := by
    rw [hstep]
    simp [H,show (2*k+1)%2=1 by omega]
  refine ⟨F,M,hM,hone,?_⟩
  intro k ω
  rw [show 2*(k+1)=2*k+1+1 by omega,hstep,hone]
  simp only [H,ite_eq_right (by omega : ¬ (2*k+1+1<2 ∨ (2*k+1+1)%2=1)),
    show 2*k+1+1-2=2*k by omega]
  ring

end ProSto.Martingales
