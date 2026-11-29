import ProSto.Brownian.DonskerCompactL2Control
import ProSto.Brownian.DonskerCenteredTailIid

/-! Genuine uniform-in-scaling-index approximation on every compact
horizon by the bounded centered truncations, derived from the actual iid
residual martingale and its vanishing variance. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donskerWalk_sub {Ω : Type*} (X Y : ℕ → Ω → ℝ) (v : ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    donskerWalk (fun k ω => X k ω - Y k ω) v n t ω =
      donskerWalk X v n t ω - donskerWalk Y v n t ω := by
  simp only [donskerWalk, donskerPolygonal, Finset.sum_sub_distrib, mul_sub, add_div, sub_div]
  ring

theorem donskerHorizonWalk_centered_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (v : ℝ) (m n : ℕ) (R : ℝ≥0) (ω : Ω) :
    donskerHorizonWalk X v n R ω - donskerHorizonWalk (donskerCenteredTruncate P X m) v n R ω =
      donskerHorizonWalk (donskerCenteredTail P X m) v n R ω := by
  ext t
  exact (donskerWalk_sub X (donskerCenteredTruncate P X m) v n t.val ω).symm

theorem donsker_uniform_centered_truncation_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) (R : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ,
      Integrable (fun ω => ‖donskerHorizonWalk X v n R ω -
        donskerHorizonWalk (donskerCenteredTruncate P X m) v n R ω‖^2) P ∧
      (∫ ω, ‖donskerHorizonWalk X v n R ω -
        donskerHorizonWalk (donskerCenteredTruncate P X m) v n R ω‖^2 ∂P) < ε := by
  have hlim : Tendsto (fun m => 4*((R : ℝ)+1)*Var[donskerCenteredTail P X m 0; P]/v)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((donskerCenteredTail_variance_zero P X hm hL2).const_mul (4*((R : ℝ)+1))).div_const v
  obtain ⟨m₀, hm₀⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨m₀, fun m hlarge n => ?_⟩
  have hb := donsker_compact_L2_control P (donskerCenteredTail P X m)
    (donskerCenteredTail_measurable P X hm m) (donskerCenteredTail_independent P X hi m)
    (donskerCenteredTail_identDistrib P X heq m) (donskerCenteredTail_memLp P X hm heq hL2 m 0)
    (donskerCenteredTail_mean_zero P X hm heq hL2 hc m 0) v hv R n
  simp only [donskerHorizonWalk_centered_tail]
  exact ⟨hb.1, hb.2.trans_lt (hm₀ m hlarge)⟩

end ProSto.Brownian
