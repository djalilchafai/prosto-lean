import ProSto.Martingales.SourceExam2425ReinforcementLinear

/-! Repair for stage `exam2425-reinforcement-linear-u3c`: the solution display
`examen-prosto-2024-2025.tex` lines 761–767, read with the standard frozen-variable
shorthand at line 764, link by link. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval

noncomputable section

namespace ProSto.Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)

include hU hind hlaw in
/-- Solution lines 760–767, every link of the printed chain (linear reinforcement):
1. `1 + S_{n+1}(α) = 1 + S_n(α) + 1_{X_{n+1}=α}`;
2. `𝔼(1+S_{n+1}(α) | ℱ_n) = 1 + S_n(α) + 𝔼(1_{X_{n+1}=α} | ℱ_n)`;
3. `1_{X_{n+1}=α} = 1_{U_{n+1} ≤ (1+S_n(α))/(n+2)}`;
4. frozen-variable value: `𝔼(1_{U_{n+1} ≤ x}) = x` for every fixed `x ∈ [0,1]`, and
   `𝔼(1_{U_{n+1} ≤ M_n} | ℱ_n) = M_n` (the reading of line 764);
5. `𝔼(1+S_{n+1}(α) | ℱ_n) = 1 + S_n(α) + (1+S_n(α))/(n+2) = (2+(n+1))(1+S_n(α))/(2+n)`. -/
theorem source_exam2425_reinforcement_linear_solution_chain (x0 : Bool) (n : ℕ) :
    let S := fun m ω => (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) m : ℝ)
    let M := fun ω => reinfLinM x0 (fun k => U k ω) n
    let indX := fun ω => if (reinfPath reinfLin x0 (fun k => U k ω) (n + 1)).1 = true then (1 : ℝ) else 0
    let indU := fun ω => if (U (n + 1) ω : ℝ) ≤ M ω then (1 : ℝ) else 0
    (∀ ω, 1 + S (n + 1) ω = 1 + S n ω + indX ω) ∧
    P[fun ω => 1 + S (n + 1) ω | reinfFiltration U hU n] =ᵐ[P]
      (fun ω => 1 + S n ω + (P[indX | reinfFiltration U hU n]) ω) ∧
    (∀ ω, indX ω = indU ω) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∫ ω, (if (U (n + 1) ω : ℝ) ≤ x then (1 : ℝ) else 0) ∂P = x) ∧
    P[indU | reinfFiltration U hU n] =ᵐ[P] M ∧
    P[fun ω => 1 + S (n + 1) ω | reinfFiltration U hU n] =ᵐ[P] (fun ω => 1 + S n ω + M ω) ∧
    ∀ ω, 1 + S n ω + M ω = (2 + ((n : ℝ) + 1)) * ((1 + S n ω) / (2 + n)) := by
  intro S M indX indU
  set ℱ := reinfFiltration U hU
  have hXU (ω : Ω) : indX ω = indU ω := by
    simp only [indX, indU, M]; rw [reinf_linear_choice]
    by_cases h : (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n <;> simp [h]
  have h1 (ω : Ω) : 1 + S (n + 1) ω = 1 + S n ω + indX ω := by
    simp only [S, indX]; rw [reinfSα_succ]; push_cast
    cases (reinfPath reinfLin x0 (fun k => U k ω) (n + 1)).1 <;> simp <;> ring
  have hSm : Measurable[ℱ n] (fun ω => 1 + S n ω) :=
    measurable_const.add ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n))
  have hSint : Integrable (fun ω => 1 + S n ω) P :=
    (integrable_const ((n : ℝ) + 1)).mono' (hSm.mono (ℱ.le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have h' : S n ω ≤ n := by
          show (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ) ≤ n
          exact_mod_cast reinfSα_le (reinfPath reinfLin x0 (fun k => U k ω)) n
        have h0 : 0 ≤ S n ω := Nat.cast_nonneg _
        rw [Real.norm_of_nonneg (by linarith)]; linarith)
  have hindX_eq : indX = indU := funext hXU
  have hs : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ M ω} :=
    measurableSet_le (measurable_subtype_coe.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
  have hindU_int : Integrable indU P := by
    have : indU = {ω | (U (n + 1) ω : ℝ) ≤ M ω}.indicator (fun _ => 1) := by
      funext ω; simp [indU, Set.indicator_apply]
    rw [this]; exact (integrable_const 1).indicator hs
  have h2 : P[fun ω => 1 + S (n + 1) ω | ℱ n] =ᵐ[P]
      (fun ω => 1 + S n ω + (P[indX | ℱ n]) ω) := by
    rw [show (fun ω => 1 + S (n + 1) ω) = (fun ω => 1 + S n ω) + indX from funext h1]
    refine (condExp_add hSint (hindX_eq ▸ hindU_int) _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le n) hSm.stronglyMeasurable hSint]
    rfl
  have hK : P[indU | ℱ n] =ᵐ[P] M :=
    reinf_condExp_indicator_le P U hU hind hlaw n M (reinfLinM_adapted U hU x0 n)
      (fun ω => reinfLinM_mem x0 _ n)
  have hfrozen (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∫ ω, (if (U (n + 1) ω : ℝ) ≤ x then (1 : ℝ) else 0) ∂P = x := by
    have hm := reinf_measure_inter_le P U hU hind hlaw n (fun _ => x) measurable_const
      (fun _ => hx) univ MeasurableSet.univ
    rw [univ_inter, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at hm
    have hsx : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ x} :=
      measurableSet_le (measurable_subtype_coe.comp (hU (n + 1))) measurable_const
    have e : (fun ω => if (U (n + 1) ω : ℝ) ≤ x then (1 : ℝ) else 0) =
        {ω | (U (n + 1) ω : ℝ) ≤ x}.indicator (fun _ => 1) := by
      funext ω; simp [Set.indicator_apply]
    rw [e, integral_indicator_const _ hsx, smul_eq_mul, mul_one, measureReal_def, hm,
      ENNReal.toReal_ofReal hx.1]
  have h5 := (source_exam2425_reinforcement_linear_solution_step_corrected P U hU hind hlaw x0 n)
  refine ⟨h1, h2, hXU, hfrozen, hK, h5.1, h5.2⟩
