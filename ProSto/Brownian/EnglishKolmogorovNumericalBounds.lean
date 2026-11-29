import ProSto.Brownian.SourceKolmogorovTelescoping

/-! English D24. The two consecutive numerical estimates in the dyadic
chaining calculation each have their own exponent restriction. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_kolmogorov_two_tail_constant (γ C : ℝ) (hγ : 0 < γ) (hC : 0 < C) (n : ℕ) :
    let q := (1/2:ℝ)^γ
    let L := 3*C*q^n+2*∑' k : ℕ, C*q^(n+k+1)
    L = (3+2*q/(1-q))*C*q^n ∧ (L ≤ (3+1/(1-q))*C*q^n ↔ 1 ≤ γ) := by
  let q := (1/2:ℝ)^γ
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hs : HasSum (fun k : ℕ => C*q^(n+k+1)) (C*q^n*q/(1-q)) := by
    convert (hasSum_geometric_of_lt_one hq.le hq1).mul_left (C*q^n*q) using 1
    · ext k; rw [pow_succ,pow_add]; ring
    · ring
  change _ = (3+2*q/(1-q))*C*q^n ∧ (_ ≤ (3+1/(1-q))*C*q^n ↔ 1 ≤ γ)
  have hl : 3*C*q^n+2*∑' k : ℕ, C*q^(n+k+1) = (3+2*q/(1-q))*C*q^n := by rw [hs.tsum_eq]; ring
  refine ⟨hl,?_⟩
  rw [hl,mul_le_mul_iff_left₀ (pow_pos hq n),mul_le_mul_iff_left₀ hC,add_le_add_iff_left,
    div_le_div_iff_of_pos_right (sub_pos.mpr hq1)]
  have hpow : q ≤ (1/2:ℝ) ↔ 1 ≤ γ := by
    simpa [q] using (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (1/2:ℝ)<1) : (1/2:ℝ)^γ ≤ (1/2:ℝ)^(1:ℝ) ↔ 1 ≤ γ)
  exact (show 2*q ≤ 1 ↔ q ≤ 1/2 by constructor <;> intro h <;> linarith).trans hpow

theorem english_kolmogorov_dyadic_conversion_counterexample :
    let s : unitInterval := 0
    let t : unitInterval := ⟨5/8,by norm_num⟩
    let γ := (2:ℝ)
    let n := (0:ℕ)
    KolmogorovDyadicPoint s ∧ KolmogorovDyadicPoint t ∧ s<t ∧
      1/(2:ℝ)^(n+1)<(t:ℝ)-s ∧ (t:ℝ)-s ≤ 1/(2:ℝ)^n ∧
      ∀ C' : ℝ, 0<C' → 2*C'*((t:ℝ)-s)^γ < C'*((1/2:ℝ)^γ)^n ∧
        C'*((1/2:ℝ)^γ)^n ≤ 2^γ*C'*((t:ℝ)-s)^γ := by
  dsimp only
  refine ⟨⟨0,0,by norm_num,by norm_num [kolmogorovGridPoint]⟩,
    ⟨3,5,by norm_num,by norm_num [kolmogorovGridPoint]⟩,by change (0:ℝ)<5/8; norm_num,by norm_num,by norm_num,?_⟩
  intro C' h
  norm_num <;> constructor <;> nlinarith

end ProSto.Brownian
