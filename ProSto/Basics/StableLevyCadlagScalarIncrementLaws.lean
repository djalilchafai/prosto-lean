import ProSto.Basics.StableLevyCadlagIncrementLaws
import ProSto.Basics.StableLevyCadlagProcessMarginalLaws

/-! Actual stationary increment laws and initial zero of the constructed
càdlàg process, including zero-length increments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_sub_hasLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun z : ℕ → ℝ => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z-
      stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 s z)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (t-s))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let v : Fin 2 → ℝ≥0 := ![s,t]
  have hv : Monotone v := Fin.monotone_iff_le_succ.mpr (fun i => by fin_cases i;exact hst)
  have hvec := stableLevyCadlagProcess_increment_vector_law α p hα hα2 hp0 hp1 u hu0 hu v hv
  have he := stableLevyFiniteIncrementLaw_eval α p hα hα2 hp0 hp1
    (fun j : Fin 1 => v j.succ-v j.castSucc) 0
  have hh := he.fun_comp hvec
  have ht : v (Fin.succ (0 : Fin 1)) = t := rfl
  have hs : v (Fin.castSucc (0 : Fin 1)) = s := rfl
  rw [ht,hs] at hh
  exact hh

theorem stableLevyCadlagProcess_zero_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) :
    stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 0 =ᵐ[
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))] (fun _ => 0) := by
  have hl := stableLevyCadlagProcess_hasLaw α p hα hα2 hp0 hp1 u hu0 hu 0
  rw [stableLevyProcessMarginal_zero] at hl
  exact hl.ae_eq_of_dirac

end ProSto.Basics
