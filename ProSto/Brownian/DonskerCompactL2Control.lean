import ProSto.Brownian.DonskerCompactRestriction
import ProSto.Brownian.DonskerDiscreteMaximumMoments

/-! Uniform compact-horizon L² control of the actual polygonal paths.
The second moment of their discrete maximum comes from the actual iid
martingale and Doob, not an assumed maximal or tightness interface. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Martingales
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_compact_L2_control {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (v : ℝ) (hv : 0 < v) (R : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => ‖donskerHorizonWalk X v n R ω‖^2) P ∧
      (∫ ω, ‖donskerHorizonWalk X v n R ω‖^2 ∂P) ≤
        4*((R : ℝ)+1)*Var[X 0; P]/v := by
  by_cases hn0 : n=0
  · subst n
    have hz (ω : Ω) : donskerHorizonWalk X v 0 R ω = 0 := by
      ext t
      exact donskerWalk_zero_index X v t.val ω
    simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
    exact ⟨integrable_zero _ _ _, div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (variance_nonneg _ _)) hv.le⟩
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let N := ⌊(n : ℝ)*(R : ℝ)⌋₊
  let σ := Real.sqrt ((n : ℝ)*v)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hn hv)
  have hMaxLp := donskerDiscreteMaximum_memLp P X hm (fun j => (heq j).memLp_iff.mpr hL2) N
  have hMaxInt := (memLp_two_iff_integrable_sq hMaxLp.aestronglyMeasurable).mp hMaxLp
  have hMajorInt : Integrable (fun ω => (donskerDiscreteMaximum X N ω / σ)^2) P := by
    simpa only [div_pow] using hMaxInt.div_const (σ^2)
  have hbound (ω : Ω) : ‖donskerHorizonWalk X v n R ω‖^2 ≤ (donskerDiscreteMaximum X N ω/σ)^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (donskerDiscreteMaximum_nonneg X N ω) hσ.le)).mpr
    exact donskerHorizonWalk_maximum_bound X v n R ω
  have hInt : Integrable (fun ω => ‖donskerHorizonWalk X v n R ω‖^2) P :=
    hMajorInt.mono' ((donskerHorizonWalk_measurable X hm v n R).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖donskerHorizonWalk X v n R ω‖)] using hbound ω)
  refine ⟨hInt, ?_⟩
  have hMaxBound := donskerDiscreteMaximum_second_moment P X hm hi heq hL2 hc N
  have hN : (N : ℝ) ≤ (n : ℝ)*(R : ℝ) := Nat.floor_le (mul_nonneg hn.le R.2)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hN1 : (N : ℝ)+1 ≤ (n : ℝ)*((R : ℝ)+1) := by nlinarith
  calc
    (∫ ω, ‖donskerHorizonWalk X v n R ω‖^2 ∂P) ≤
        ∫ ω, (donskerDiscreteMaximum X N ω/σ)^2 ∂P :=
      integral_mono hInt hMajorInt hbound
    _ = (∫ ω, (donskerDiscreteMaximum X N ω)^2 ∂P) / ((n : ℝ)*v) := by
      simp_rw [div_pow]
      rw [integral_div, Real.sq_sqrt (mul_nonneg hn.le hv.le)]
    _ ≤ (4*((N : ℝ)+1)*Var[X 0; P]) / ((n : ℝ)*v) :=
      div_le_div_of_nonneg_right hMaxBound (mul_nonneg hn.le hv.le)
    _ ≤ (4*((n : ℝ)*((R : ℝ)+1))*Var[X 0; P]) / ((n : ℝ)*v) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (variance_nonneg _ _))
        (mul_nonneg hn.le hv.le)
    _ = 4*((R : ℝ)+1)*Var[X 0; P]/v := by
      field_simp [hn.ne', hv.ne']
      <;> ring

end ProSto.Brownian
