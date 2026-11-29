import ProSto.Brownian.SourceBrownianTransientGrid
import ProSto.Brownian.SourceStrongLawReflection

/-! Escape of every finite-dimensional zero-start Brownian path from compact
sets in dimensions at least three, in continuous time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem reflection_escape_bound (k : ℕ) (hk : k ≠ 0) :
    4*Real.exp (-(brownianEscapeScale k)^2/2) ≤
      (4*(2:ℝ)^8*(Nat.factorial 8 : ℝ)) * (1/(k:ℝ)^2) := by
  let x := brownianEscapeScale k
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hx : x^16=(k : ℝ)^2 := by
    rw [show x=(k : ℝ)^(1/8:ℝ) from rfl,←Real.rpow_mul_natCast hkR.le]
    norm_num
  have he := Real.pow_div_factorial_le_exp (x^2/2) (by positivity : 0≤x^2/2) 8
  have hprod : (k : ℝ)^2 ≤ (2:ℝ)^8*(Nat.factorial 8 : ℝ)*Real.exp (x^2/2) := by
    rw [←hx]
    calc
      x^16 = (2:ℝ)^8*(x^2/2)^8 := by ring
      _ ≤ _ := by
        have hn := (div_le_iff₀ (by positivity : (0:ℝ)<(Nat.factorial 8 : ℝ))).mp he
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hn) (by positivity)
  change 4*Real.exp (-x^2/2) ≤ _
  rw [neg_div,Real.exp_neg]
  calc
    _ = 4 / Real.exp (x^2/2) := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      field_simp [ne_of_gt hkR]
      nlinarith [hprod]

private theorem scalar_unit_oscillations_eventually_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ t : ℝ≥0, (k : ℝ≥0) ≤ t → t ≤ k+1 →
      |X t ω-X k ω| < brownianEscapeScale k := by
  let A := fun k => {ω | brownianEscapeScale k ≤ reflectionUnitOscillation X k ω}
  let C := 4*(2:ℝ)^8*(Nat.factorial 8 : ℝ)
  have bound (k : ℕ) (hk : k ≠ 0) : P (A k) ≤ ENNReal.ofReal (C*(1/(k : ℝ)^2)) := by
    have h := (reflection_unit_oscillation_subgaussian hX hm).1 k (brownianEscapeScale k)
      (by unfold brownianEscapeScale; positivity)
    exact (h.1.trans h.2).trans (ENNReal.ofReal_le_ofReal (reflection_escape_bound k hk))
  have hs : Summable (fun k : ℕ => C*(1/(k : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left C
  have hsum : (∑' n : ℕ, P (A (n+1))) < ∞ := by
    apply (ENNReal.tsum_le_tsum (fun n => bound (n+1) (Nat.succ_ne_zero n))).trans_lt
    exact ((summable_nat_add_iff 1).mpr hs).tsum_ofReal_ne_top.lt_top
  filter_upwards [ae_eventually_notMem hsum.ne,hX.cont] with ω hω hc
  rw [eventually_atTop] at hω ⊢
  obtain ⟨N,hN⟩ := hω
  refine ⟨N+1,?_⟩
  rintro (_|k) hk t hlo hhi
  · omega
  · let n := k+1
    have hsmall : reflectionUnitOscillation X n ω < brownianEscapeScale n := lt_of_not_ge (hN k (by omega))
    apply lt_of_le_of_lt ?_ hsmall
    have hshift : Continuous (fun v : ℝ≥0 => |X ((n:ℝ≥0)+v) ω-X n ω|) :=
      ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).abs
    apply le_csSup (isCompact_Icc.bddAbove_image hshift.continuousOn)
    refine ⟨t-(n:ℝ≥0),⟨zero_le,(tsub_le_iff_right).mpr (by simpa [n,add_comm] using hhi)⟩,?_⟩
    change |X ((n : ℝ≥0)+(t-(n : ℝ≥0))) ω-X n ω| = |X t ω-X n ω|
    rw [add_tsub_cancel_of_le hlo]

theorem source_brownian_transient_high_dimension
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 3 ≤ d) {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => ‖B t ω‖) atTop atTop ∧
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∀ᶠ t : ℝ≥0 in atTop, B t ω ∉ K := by
  have hsc (i : Fin 3) := scalar_unit_oscillations_eventually_small
    (hB.zeroStart_coordinate_isBrownianReal h0 (i.castLE hd))
    (fun t => (measurable_pi_apply _).comp (hB.measurable t))
  filter_upwards [brownian_three_coordinate_grid_escape hd hB h0,ae_all_iff.mpr hsc] with ω hgrid hstep
  have hall := Filter.eventually_all.mpr hstep
  let N := fun t : ℝ≥0 => ⌊(t:ℝ)⌋₊
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have lower : ∀ᶠ t : ℝ≥0 in atTop, brownianEscapeScale (N t) ≤ ‖B t ω‖ := by
    filter_upwards [hn.eventually hgrid,hn.eventually hall] with t hg hs
    obtain ⟨i,hi⟩ := hg
    have hlo : (N t : ℝ≥0) ≤ t := by exact_mod_cast (Nat.floor_le t.coe_nonneg)
    have hhi : t ≤ (N t : ℝ≥0)+1 := by exact_mod_cast (Nat.lt_floor_add_one (t:ℝ)).le
    have hb := hs i t hlo hhi
    let j := i.castLE hd
    have ha : |B (N t) ω j| ≤ |B t ω j-B (N t) ω j| + |B t ω j| := by
      simpa only [abs_sub_comm (B t ω j),sub_add_cancel] using
        (abs_add_le (B (N t) ω j - B t ω j) (B t ω j))
    have hnorm := norm_le_pi_norm (B t ω) j
    change |B t ω j| ≤ _ at hnorm
    exact le_trans (by linarith only [hi,hb,ha] : brownianEscapeScale (N t) ≤ |B t ω j|) hnorm
  have ht := tendsto_atTop_mono' atTop lower (brownianEscapeScale_tendsto.comp hn)
  refine ⟨ht,fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  exact (ht.eventually (eventually_gt_atTop R)).mono fun t h htK => (not_le_of_gt h) (hR _ htK)

end ProSto.Brownian
