import ProSto.Brownian.KolmogorovDyadicGridMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The commented union in Brownian lines 1502–1504 stops at n rather than 2ⁿ. -/
open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Brownian

/-- At the first dyadic level the 1-Lipschitz positive-part path has only its
second increment at the printed threshold. It satisfies the global increment
moment bound with p=2, ε=1 and c=1 on the actual one-point probability space. -/
theorem archived_kolmogorov_wrong_union_counterexample :
    let P := Measure.dirac ()
    let X := fun t : ℝ≥0 => fun _ : Unit => max 0 ((t : ℝ)-1/2)
    (∀ s t, Integrable (fun ω => ‖X s ω-X t ω‖^(2 : ℕ)) P ∧
      (∫ ω, ‖X s ω-X t ω‖^(2 : ℕ) ∂P) ≤ |(s : ℝ)-(t : ℝ)|^2) ∧
    P {ω | ∃ k : Fin (2^1), (1/2 : ℝ) ≤
      ‖X (kolconDyadicTime 1 (k.val+1)) ω-X (kolconDyadicTime 1 k.val) ω‖} = 1 ∧
    P {ω | ∃ k : Fin 1, (1/2 : ℝ) ≤
      ‖X (kolconDyadicTime 1 (k.val+1)) ω-X (kolconDyadicTime 1 k.val) ω‖} = 0 := by
  dsimp only
  constructor
  · intro s t
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    simpa [max_comm (0 : ℝ), sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs ((s : ℝ)-1/2) ((t : ℝ)-1/2) 0
  · constructor
    · have hu : {ω : Unit | ∃ k : Fin (2^1), (1/2 : ℝ) ≤
          ‖max 0 ((kolconDyadicTime 1 (k.val+1) : ℝ)-1/2) -
            max 0 ((kolconDyadicTime 1 k.val : ℝ)-1/2)‖} = univ := by
        apply Set.eq_univ_of_forall
        intro _
        exact ⟨1, by norm_num [kolconDyadicTime, Real.norm_eq_abs]⟩
      rw [hu, measure_univ]
    · have he : {ω : Unit | ∃ k : Fin 1, (1/2 : ℝ) ≤
          ‖max 0 ((kolconDyadicTime 1 (k.val+1) : ℝ)-1/2) -
            max 0 ((kolconDyadicTime 1 k.val : ℝ)-1/2)‖} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, notMem_empty, iff_false, not_exists]
        intro k
        fin_cases k
        norm_num [kolconDyadicTime, Real.norm_eq_abs]
      rw [he, measure_empty]

end ProSto.Brownian
