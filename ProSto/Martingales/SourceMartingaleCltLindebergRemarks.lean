import ProSto.Martingales.MartingaleCltFullSourceTheorem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! ch-martingales.tex lines 2738–2774: remarks on the conditional Lindeberg
condition (ii) of Theorem `tlcmart`: it holds automatically for uniformly bounded
increments; the conditional Lyapunov condition (ii') implies it (via Markov's
inequality); and for `σ_n² = n` the uniform bound (ii'') on conditional moments
of order `2p > 2` implies (ii').

The conditional moments `E(|Δ_k|^{2p} | F_{k-1})` of (ii') and (ii'') are taken as
conditional Lebesgue expectations `P⁻[· | F_{k-1}]` of `[0,∞]`-valued variables,
so no integrability of `|Δ_k|^{2p}` is assumed (as in the source).
Source `k = 1..n` is Lean `k = 0..n-1` with `Δ_{k+1} = M (k+1) - M k`, `F_k`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The conditional Lyapunov sum of (ii'):
`σ_n^{-2p} Σ_{k=1}^n E(|Δ_k|^{2p} | F_{k-1})`, with values in `[0,∞]`. -/
def sourceLyapunovSum (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (σ : ℕ → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (σ n) ^ (2*p)) *
    ∑ k ∈ Finset.range n,
      condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω

/-- Lines 2747–2749 (refined target `bounded-increments-Lindeberg`): if the
increments are uniformly bounded, `|Δ_k| ≤ C` a.s., then since `σ_n → ∞` the
indicators vanish for `n` large: the conditional Lindeberg sums are a.s. zero for
all large `n`, hence (ii) holds. -/
theorem source_bounded_increments_lindeberg (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop)
    (C : ℝ) (hC : ∀ k, ∀ᵐ ω ∂P, |M (k+1) ω - M k ω| ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᶠ n in atTop, martingaleCltOriginalLindeberg P ℱ M σ δ n =ᵐ[P] 0) ∧
    TendstoInMeasure P (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ) := by
  have hev : ∀ᶠ n in atTop, martingaleCltOriginalLindeberg P ℱ M σ δ n =ᵐ[P] 0 := by
    filter_upwards [hσ.eventually_ge_atTop (C/δ)] with n hn
    have hCd : C ≤ δ * σ n := by
      have := (div_le_iff₀ hδ).mp hn; linarith
    have hk : ∀ᵐ ω ∂P, ∀ k, P[(fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z)) | ℱ k] ω = 0 := by
      apply ae_all_iff.mpr
      intro k
      have h0 : (fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z)) =ᵐ[P] 0 := by
        filter_upwards [hC k] with z hz
        simp only [martingaleCltTailSquare, Pi.zero_apply]
        rw [ite_eq_right (by linarith)]
      have h1 : P[(fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z)) | ℱ k] =ᵐ[P]
          P[(0 : Ω → ℝ) | ℱ k] := condExp_congr_ae h0
      rw [condExp_zero] at h1
      filter_upwards [h1] with ω hω
      simpa using hω
    filter_upwards [hk] with ω hω
    simp [martingaleCltOriginalLindeberg, hω]
  refine ⟨hev, ?_⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev] with n hn
  apply measure_mono_null (t := {ω | martingaleCltOriginalLindeberg P ℱ M σ δ n ω ≠ 0})
  · intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
    intro h0; rw [h0] at hω; simp at hω; linarith
  · exact hn

/-- Lines 2761–2763, the pointwise Markov-type inequality:
`1{|x| ≥ εσ} ≤ (|x|/(εσ))^{2(p-1)}`, hence
`x² 1{|x| ≥ εσ} ≤ |x|^{2p}/(εσ)^{2(p-1)}` (and a fortiori with the strict indicator). -/
theorem source_lyapunov_pointwise (x a p : ℝ) (ha : 0 < a) (hp : 1 < p) :
    (if a ≤ |x| then (1:ℝ) else 0) ≤ (|x| / a) ^ (2*(p-1)) ∧
    (if a ≤ |x| then x^2 else 0) ≤ |x| ^ (2*p) / a ^ (2*(p-1)) ∧
    martingaleCltTailSquare a x ≤ |x| ^ (2*p) / a ^ (2*(p-1)) := by
  have hq : 0 < 2*(p-1) := by linarith
  have hge : (if a ≤ |x| then x^2 else 0) ≤ |x| ^ (2*p) / a ^ (2*(p-1)) := by
    split_ifs with h
    · rw [le_div_iff₀ (Real.rpow_pos_of_pos ha _)]
      have hx : 0 < |x| := ha.trans_le h
      have h2p : |x| ^ (2*p) = |x| ^ (2:ℝ) * |x| ^ (2*(p-1)) := by
        rw [← Real.rpow_add hx]; ring_nf
      rw [h2p, ← sq_abs x, ← Real.rpow_natCast |x| 2]
      push_cast
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le h hq.le)
        (Real.rpow_nonneg (abs_nonneg x) _)
    · exact div_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
        (Real.rpow_nonneg ha.le _)
  refine ⟨?_, hge, ?_⟩
  · split_ifs with h
    · exact Real.one_le_rpow ((one_le_div ha).mpr h) hq.le
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg x) ha.le) _
  · refine le_trans ?_ hge
    unfold martingaleCltTailSquare
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.le h2
    · exact sq_nonneg x
    · exact le_rfl

/-- Conditional Markov inequality for any measurable `0 ≤ g ≤ x²` with
`g(x) ≤ |x|^{2p}/a^{2(p-1)}`. -/
theorem source_lyapunov_conditional_of (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (a p : ℝ) (ha : 0 < a) (g : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg2 : ∀ x, g x ≤ x^2)
    (hgp : ∀ x, g x ≤ |x| ^ (2*p) / a ^ (2*(p-1))) (k : ℕ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (P[(fun z => g (M (k+1) z - M k z)) | ℱ k] ω)
      ≤ ENNReal.ofReal (1 / a ^ (2*(p-1))) *
        condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω := by
  have hΔ : MemLp (fun z => M (k+1) z - M k z) 2 P := (hL2 (k+1)).sub (hL2 k)
  have hTm : AEStronglyMeasurable (fun z => g (M (k+1) z - M k z)) P :=
    (hgm.comp_aemeasurable hΔ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hTint : Integrable (fun z => g (M (k+1) z - M k z)) P := by
    refine Integrable.mono' hΔ.integrable_sq hTm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
    exact hg2 _
  have h1 := condLExp_ofReal (ℱ k) hTint (Eventually.of_forall fun z => hg0 _)
  have hle : (fun z => ENNReal.ofReal (g (M (k+1) z - M k z))) ≤ᵐ[P]
      (ENNReal.ofReal (1 / a ^ (2*(p-1)))) •
        (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) := by
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (Real.rpow_nonneg ha.le _))]
    apply ENNReal.ofReal_le_ofReal
    have := hgp (M (k+1) z - M k z)
    rw [div_eq_mul_inv] at this
    rw [one_div, mul_comm]
    exact this
  have h2 := condLExp_mono (mΩ := ℱ k) hle
  have h3 := condLExp_smul' (P := P) (mΩ := ℱ k)
    (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) (ENNReal.ofReal_ne_top
      (r := 1 / a ^ (2*(p-1))))
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  rw [← e1]
  refine e2.trans (le_of_eq ?_)
  rw [e3]
  rfl

/-- Lines 2761–2765: the conditional form of the Markov inequality, exactly as in
the source with the non-strict indicator,
`E(|Δ_k|² 1{|Δ_k| ≥ εσ_n} | F_{k-1}) ≤ E(|Δ_k|^{2p} | F_{k-1})/(εσ_n)^{2(p-1)}` a.s.
(the right side as a `[0,∞]`-valued conditional expectation). -/
theorem source_lyapunov_conditional_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (a p : ℝ) (ha : 0 < a) (hp : 1 < p) (k : ℕ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (P[(fun z => if a ≤ |M (k+1) z - M k z| then
        |M (k+1) z - M k z|^2 else 0) | ℱ k] ω)
      ≤ ENNReal.ofReal (1 / a ^ (2*(p-1))) *
        condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω := by
  have h := source_lyapunov_conditional_of P ℱ M hL2 a p ha
    (fun x => if a ≤ |x| then x^2 else 0)
    (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 2) measurable_const)
    (fun x => by split_ifs <;> positivity)
    (fun x => by split_ifs <;> [exact le_rfl; positivity])
    (fun x => (source_lyapunov_pointwise x a p ha hp).2.1) k
  simpa only [sq_abs] using h

/-- The same conditional inequality for the strict indicator of condition (ii). -/
theorem source_lyapunov_conditional (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (a p : ℝ) (ha : 0 < a) (hp : 1 < p) (k : ℕ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (P[(fun z => martingaleCltTailSquare a (M (k+1) z - M k z)) | ℱ k] ω)
      ≤ ENNReal.ofReal (1 / a ^ (2*(p-1))) *
        condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω :=
  source_lyapunov_conditional_of P ℱ M hL2 a p ha (fun x => martingaleCltTailSquare a x)
    (by unfold martingaleCltTailSquare
        exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          (measurable_id.pow_const 2) measurable_const)
    (fun x => martingaleCltTailSquare_nonneg _ _)
    (fun x => by unfold martingaleCltTailSquare; split_ifs <;> [exact le_rfl; positivity])
    (fun x => (source_lyapunov_pointwise x a p ha hp).2.2) k

/-- Lines 2753–2765 (refined target `conditional-Lyapunov-implies-Lindeberg`): the
conditional Lyapunov condition (ii') — for some `p > 1`,
`σ_n^{-2p} Σ_{k=1}^n E(|Δ_k|^{2p} | F_{k-1}) → 0` in probability — implies the
conditional Lindeberg condition (ii). -/
theorem source_lyapunov_implies_lindeberg (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n) (p : ℝ) (hp : 1 < p)
    (hLy : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => P {ω | ENNReal.ofReal η ≤ sourceLyapunovSum P ℱ M σ p n ω}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      TendstoInMeasure P (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ) := by
  intro δ hδ
  have hq : 0 < 2*(p-1) := by linarith
  have hD : 0 < δ ^ (2*(p-1)) := Real.rpow_pos_of_pos hδ _
  -- the a.s. comparison of the two sums
  have hcmp (n : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (martingaleCltOriginalLindeberg P ℱ M σ δ n ω) ≤
      ENNReal.ofReal (1 / δ ^ (2*(p-1))) * sourceLyapunovSum P ℱ M σ p n ω := by
    have hσn := hs n
    have ha : 0 < δ * σ n := mul_pos hδ hσn
    have hall := ae_all_iff.mpr fun k => source_lyapunov_conditional P ℱ M hL2 (δ * σ n) p ha hp k
    have hnn := ae_all_iff.mpr fun k => condExp_nonneg (m := ℱ k) (μ := P)
      (f := fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z))
      (Eventually.of_forall fun z => martingaleCltTailSquare_nonneg _ _)
    filter_upwards [hall, hnn] with ω hω hpos
    have hσ2 : 0 < (σ n)^2 := pow_pos hσn 2
    simp only [martingaleCltOriginalLindeberg, sourceLyapunovSum]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => hpos k),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hpos k)]
    calc (∑ k ∈ Finset.range n, ENNReal.ofReal
            (P[(fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z)) | ℱ k] ω)) *
            ENNReal.ofReal ((σ n ^ 2)⁻¹)
        ≤ (∑ k ∈ Finset.range n, ENNReal.ofReal (1 / (δ * σ n) ^ (2*(p-1))) *
            condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω) *
            ENNReal.ofReal ((σ n ^ 2)⁻¹) := by
          gcongr with k hk
          exact hω k
      _ = ENNReal.ofReal (1 / δ ^ (2*(p-1))) * (ENNReal.ofReal (1 / σ n ^ (2*p)) *
            ∑ k ∈ Finset.range n,
              condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω) := by
          rw [← Finset.mul_sum, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hσr : σ n ^ (2*p) = σ n ^ (2:ℝ) * σ n ^ (2*(p-1)) := by
            rw [← Real.rpow_add hσn]; ring_nf
          rw [Real.mul_rpow hδ.le hσn.le, hσr, ← Real.rpow_natCast (σ n) 2]
          push_cast
          have h1 := (Real.rpow_pos_of_pos hσn (2:ℝ)).ne'
          have h2 := (Real.rpow_pos_of_pos hσn (2*(p-1))).ne'
          have h3 := hD.ne'
          field_simp
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hη : 0 < ε * δ ^ (2*(p-1)) := mul_pos hε hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLy _ hη)
    (fun _ => bot_le) (fun n => measure_mono_ae ?_)
  have hnn := ae_all_iff.mpr fun k => condExp_nonneg (m := ℱ k) (μ := P)
    (f := fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z - M k z))
    (Eventually.of_forall fun z => martingaleCltTailSquare_nonneg _ _)
  filter_upwards [hcmp n, hnn] with ω hω hpos hmem
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hmem ⊢
  have hL0 : 0 ≤ martingaleCltOriginalLindeberg P ℱ M σ δ n ω := by
    unfold martingaleCltOriginalLindeberg
    exact div_nonneg (Finset.sum_nonneg fun k _ => hpos k) (sq_nonneg _)
  rw [abs_of_nonneg hL0] at hmem
  have h1 : ENNReal.ofReal ε ≤ ENNReal.ofReal (1 / δ ^ (2*(p-1))) *
      sourceLyapunovSum P ℱ M σ p n ω := (ENNReal.ofReal_le_ofReal hmem).trans hω
  calc ENNReal.ofReal (ε * δ ^ (2*(p-1)))
      = ENNReal.ofReal (δ ^ (2*(p-1))) * ENNReal.ofReal ε := by
        rw [mul_comm, ENNReal.ofReal_mul hD.le]
    _ ≤ ENNReal.ofReal (δ ^ (2*(p-1))) * (ENNReal.ofReal (1 / δ ^ (2*(p-1))) *
          sourceLyapunovSum P ℱ M σ p n ω) := by gcongr
    _ = sourceLyapunovSum P ℱ M σ p n ω := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, mul_one_div_cancel hD.ne',
          ENNReal.ofReal_one, one_mul]

/-- Lines 2766–2774 (refined target `uniform-conditional-higher-moments-Lyapunov`):
with `σ_n² = n`, the bound (ii'') `sup_k E(|Δ_k|^{2p} | F_{k-1}) ≤ C` (a.s., some
`p > 1`) implies the conditional Lyapunov condition (ii'). -/
theorem source_uniform_moments_imply_lyapunov (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (p : ℝ) (hp : 1 < p) (C : ℝ)
    (hC : ∀ k, ∀ᵐ ω ∂P,
      condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω ≤
        ENNReal.ofReal C) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n => P {ω | ENNReal.ofReal η ≤
      sourceLyapunovSum P ℱ M (fun n => Real.sqrt n) p n ω}) atTop (𝓝 0) := by
  intro η hη
  have hlim : Tendsto (fun n : ℕ => |C| * (n:ℝ) ^ (1-p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < p-1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_sub] using h.const_mul |C|
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop 1] with n hn hn1
  apply measure_mono_null (t := {ω | ¬ ∀ k, condLExp (ℱ k) P
      (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω ≤ ENNReal.ofReal C})
  · intro ω hω hall
    simp only [Set.mem_ofPred_eq] at hω
    apply absurd hω
    rw [not_le]
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    have hpow : Real.sqrt n ^ (2*p) = (n:ℝ) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]; ring_nf
    simp only [sourceLyapunovSum, hpow]
    calc ENNReal.ofReal (1 / (n:ℝ) ^ p) * ∑ k ∈ Finset.range n,
          condLExp (ℱ k) P (fun z => ENNReal.ofReal (|M (k+1) z - M k z| ^ (2*p))) ω
        ≤ ENNReal.ofReal (1 / (n:ℝ) ^ p) * ∑ k ∈ Finset.range n, ENNReal.ofReal |C| := by
          gcongr with k hk
          exact (hall k).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))
      _ = ENNReal.ofReal (|C| * (n:ℝ) ^ (1-p)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_sub hnpos, Real.rpow_one]
          have := (Real.rpow_pos_of_pos hnpos p).ne'
          field_simp
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hn
  · rw [← ae_iff]
    exact ae_all_iff.mpr hC

/-- Lines 2753–2758: (ii') is a sufficient condition: Theorem `tlcmart` holds with
(ii) replaced by the conditional Lyapunov condition (ii'). -/
theorem source_tlcmart_lyapunov (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω / (σ n)^2) atTop (fun _ => 1))
    (p : ℝ) (hp : 1 < p)
    (hLy : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => P {ω | ENNReal.ofReal η ≤ sourceLyapunovSum P ℱ M σ p n ω}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => M n ω / σ n) atTop id (fun _ => P) (gaussianReal 0 1) :=
  tlcmart_full_source_theorem P ℱ M hM hL2 σ hs hσ hV
    (source_lyapunov_implies_lindeberg P ℱ M hL2 σ hs p hp hLy)

end ProSto.Martingales
