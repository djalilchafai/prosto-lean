import ProSto.Brownian.DonskerCompactL2Control
import ProSto.Brownian.DonskerL2Markov

/-! Uniform boundedness in probability of the actual trajectories on each
compact horizon, from the derived original-space L² maximal estimate. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_original_uniform_compact_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) (R : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      P {ω | M < ‖donskerHorizonWalk X v n R ω‖} ≤ ENNReal.ofReal ε := by
  let C := 4*((R : ℝ)+1)*Var[X 0; P]/v
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by positivity) (variance_nonneg _ _)) hv.le
  let M := Real.sqrt (C/ε)+1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hCM : C ≤ ε*M^2 := by
    have hs : (Real.sqrt (C/ε))^2 = C/ε := Real.sq_sqrt (div_nonneg hC hε.le)
    have hsq : C/ε ≤ M^2 := by dsimp only [M]; nlinarith [Real.sqrt_nonneg (C/ε)]
    have hh := (div_le_iff₀ hε).mp hsq
    nlinarith
  refine ⟨M,hM,fun n => ?_⟩
  have hb := donsker_compact_L2_control P X hm hi heq hL2 hc v hv R n
  have hMarkov := donsker_nonnegative_L2_markov P (fun n ω => ‖donskerHorizonWalk X v n R ω‖)
    n (donskerHorizonWalk_measurable X hm v n R).norm (fun _ => norm_nonneg _) hb.1 M hM
  refine hMarkov.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (hb.2.trans hCM)

end ProSto.Brownian
