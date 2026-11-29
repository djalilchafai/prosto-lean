import ProSto.Gaussian.SourceGaussianARExamWeightedConvergence
import ProSto.Brownian.SourceStrongLawKolmogorovGrid
import ProSto.Martingales.L2MartingaleDoobMaxReindex
import ProSto.Martingales.L2MartingaleShiftedSubmartingale
import ProSto.Martingales.L2BoundedSourceConvergence
import ProSto.Martingales.SquareSubmartingale
import Mathlib.Probability.Martingale.OptionalStopping

/-! The AR exam's shifted-tail argument on the original innovation space. -/
open MeasureTheory ProbabilityTheory Filter Set
open ProSto.Martingales
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

def gaussianARExamTail {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  gaussianARExamWeighted θ ε (n+k) ω - gaussianARExamWeighted θ ε n ω

/-- Source indexing and the martingale with its correct shifted filtration. -/
theorem gaussian_ar_tail_shifted_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    let F := Filtration.natural ε (fun k => (hm k).stronglyMeasurable)
    let D := gaussianARExamTail θ ε n
    (∀ k ω, D k ω = ∑ j ∈ Finset.Ico (n+1) (n+k+1), θ^j * ε j ω) ∧
    Martingale D (martingaleShiftedFiltration F n) P ∧
    Submartingale (fun k ω => D k ω ^ 2) (martingaleShiftedFiltration F n) P := by
  intro F D
  have hM := (gaussian_ar_weighted_martingale_cauchy_bounded P θ ε hm hi hl).1
  have hD := shiftedIncrement_is_martingale F _ hM n
  have h2 := gaussian_ar_weighted_memLp P θ ε hl
  refine ⟨?_, hD, square_of_martingale_is_submartingale P _ D hD
    (fun k => (h2 (n+k)).sub (h2 n))⟩
  intro k ω
  simp [D, gaussianARExamTail, gaussianARExamWeighted, Finset.sum_Ico_eq_sub _ (by omega : n+1 ≤ n+k+1)]

/-- For a nonzero coefficient and a strictly positive shift, already the
first tail increment is not measurable in the printed time-one sigma field. -/
theorem gaussian_ar_tail_unshifted_not_adapted {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : θ ≠ 0) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) (hn : 0<n) :
    let F := Filtration.natural ε (fun k => (hm k).stronglyMeasurable)
    ¬ StronglyMeasurable[F 1] (gaussianARExamTail θ ε n 1) ∧
    ¬ Martingale (gaussianARExamTail θ ε n) F P := by
  intro F
  have hd : gaussianARExamTail θ ε n 1 = fun ω => θ^(n+1) * ε (n+1) ω := by
    funext ω
    simp [gaussianARExamTail, gaussianARExamWeighted, Finset.sum_range_succ]
  have hm1 : ∫ ω, ε (n+1) ω ∂P = 0 := (hl _).integral_eq.trans integral_id_gaussianReal
  have hz := iIndepFun.condExp_natural_ae_eq_of_lt (fun k => (hm k).stronglyMeasurable) hi
    (by omega : 1 < n+1)
  have hbad : ¬ StronglyMeasurable[F 1] (gaussianARExamTail θ ε n 1) := by
    rw [hd]
    intro had
    have hε := ((hl (n+1)).memLp (memLp_id_gaussianReal 2)).integrable (by norm_num)
    have hfix := condExp_of_stronglyMeasurable (F.le 1) had (hε.const_mul (θ^(n+1)))
    have hsc := condExp_smul (μ := P) (m := F 1) (θ^(n+1)) (ε (n+1))
    let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1:NNReal) ≠ 0)
    have hnon : ∀ᵐ ω ∂P, ε (n+1) ω ≠ 0 :=
      (hl (n+1)).ae_iff (by fun_prop) |>.mpr ((gaussianReal 0 1).ae_ne 0)
    obtain ⟨ω,hs,he,hne⟩ := (hsc.and (hz.and hnon)).exists
    change P[(fun ω => θ^(n+1)*ε (n+1) ω) | F 1] ω = θ^(n+1) * P[ε (n+1) | F 1] ω at hs
    rw [hfix, he, hm1, mul_zero] at hs
    exact (mul_ne_zero (pow_ne_zero _ hθ) hne) hs
  exact ⟨hbad, fun h => hbad (h.stronglyAdapted 1)⟩

/-- The printed filtration works exactly for the zero shift or the zero
coefficient. The corrected shifted filtration works in every case. -/
theorem gaussian_ar_tail_unshifted_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    let F := Filtration.natural ε (fun k => (hm k).stronglyMeasurable)
    Martingale (gaussianARExamTail θ ε n) F P ↔ n=0 ∨ θ=0 := by
  intro F
  constructor
  · intro h
    by_contra! he
    exact (gaussian_ar_tail_unshifted_not_adapted P θ he.2 ε hm hi hl n (Nat.pos_of_ne_zero he.1)).2 h
  · rintro (rfl|rfl)
    · have h := (gaussian_ar_tail_shifted_martingale P θ ε hm hi hl 0).2.1
      have hF : martingaleShiftedFiltration F 0 = F :=
        Filtration.ext (funext fun n => by simp [martingaleShiftedFiltration])
      rw [← hF]
      exact h
    · have hD : gaussianARExamTail 0 ε n = 0 := by
        funext k ω
        simp [gaussianARExamTail, gaussian_ar_weighted_zero]
      rw [hD]
      exact martingale_zero ℝ F P

/-- Explicit subcritical iid standard-normal countermodel to the printed
unshifted-filtration statement, with n=1, m=1 and θ=1/2. -/
theorem gaussian_ar_tail_filtration_counterexample :
    let P := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    let ε (k : ℕ) (ω : ℕ → ℝ) := ω k
    let F := Filtration.natural ε (fun k => (measurable_pi_apply k).stronglyMeasurable)
    ¬ Martingale (gaussianARExamTail (1/2) ε 1) F P := by
  intro P ε F
  exact (gaussian_ar_tail_unshifted_not_adapted P (1/2) (by norm_num) ε
    (fun k => measurable_pi_apply k) (iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id))
    (fun k => ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩)
    1 (by decide)).2

private theorem tail_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n k : ℕ) :
    (∫ ω, gaussianARExamTail θ ε n k ω ^ 2 ∂P) =
      ∑ j ∈ Finset.Ico (n+1) (n+k+1), |θ|^(2*j) := by
  let D := gaussianARExamTail θ ε n k
  have h2 : MemLp D 2 P := (gaussian_ar_weighted_memLp P θ ε hl (n+k)).sub
    (gaussian_ar_weighted_memLp P θ ε hl n)
  have he := l2Source_norm_sq_eq_integral_sq (h2.toLp D)
  rw [Lp.norm_toLp, toReal_eLpNorm] at he
  have hI : (∫ ω, ((h2.toLp D) ω)^2 ∂P) = ∫ ω, D ω ^ 2 ∂P :=
    integral_congr_ae (h2.coeFn_toLp.mono fun ω hh => congrArg (· ^ 2) hh)
  exact hI.symm.trans (he.symm.trans ((gaussian_ar_weighted_tail_energy P θ ε hi hl).2 n k))

/-- Doob applied to the square of the shifted martingale gives the sharp
constant one on the original sample space, including M=0. -/
theorem gaussian_ar_tail_finite_maximal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n M : ℕ) (c : ℝ) (hc : 0<c) :
    P {ω | ∃ k ≤ M, c ≤ |gaussianARExamTail θ ε n k ω|} ≤
      ENNReal.ofReal (∑ j ∈ Finset.Ico (n+1) (n+M+1), |θ|^(2*j)) / ENNReal.ofReal (c^2) := by
  let D := gaussianARExamTail θ ε n
  let Q := fun k ω => D k ω ^ 2
  let E := {ω | c^2 ≤ (Finset.range (M+1)).sup' Finset.nonempty_range_add_one (fun k => Q k ω)}
  have hsub := (gaussian_ar_tail_shifted_martingale P θ ε hm hi hl n).2.2
  have hmax := maximal_ineq hsub (fun k ω => sq_nonneg _) (ε := ⟨c^2,sq_nonneg _⟩) M
  have hE : {ω | ∃ k ≤ M, c ≤ |D k ω|} ⊆ E := by
    rintro ω ⟨k,hk,hh⟩
    have hs := (sq_le_sq₀ hc.le (abs_nonneg _)).mpr hh
    rw [sq_abs] at hs
    exact hs.trans (Finset.le_sup' (fun k => Q k ω) (Finset.mem_range.mpr (by omega)))
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hc)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  refine (mul_le_mul_right (measure_mono (μ := P) hE) _).trans ?_
  calc
    ENNReal.ofReal (c^2) * P E ≤ ENNReal.ofReal (∫ ω in E, Q M ω ∂P) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg c)]
      exact hmax
    _ ≤ ENNReal.ofReal (∫ ω, D M ω ^ 2 ∂P) := by
      apply ENNReal.ofReal_le_ofReal
      exact setIntegral_le_integral ((gaussian_ar_weighted_memLp P θ ε hl (n+M)).sub
        (gaussian_ar_weighted_memLp P θ ε hl n)).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := congrArg ENNReal.ofReal (tail_second_moment P θ ε hi hl n M)

/-- The alternative finite-horizon proof arises from Kolmogorov's maximal
inequality for the independent, centered tail summands themselves. -/
theorem gaussian_ar_tail_kolmogorov_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n M : ℕ) (c : ℝ) (hc : 0<c) :
    P {ω | ∃ k ≤ M, c ≤ |gaussianARExamTail θ ε n k ω|} ≤
      ENNReal.ofReal (∑ j ∈ Finset.Ico (n+1) (n+M+1), |θ|^(2*j)) / ENNReal.ofReal (c^2) := by
  cases M with
  | zero =>
    simp [gaussianARExamTail, hc.not_ge]
  | succ M =>
    let i := fun k : ℕ => (n+1)+k
    let d := fun k ω => θ^(i k) * ε (i k) ω
    have hd (k : ℕ) : Measurable (d k) := measurable_const.mul (hm _)
    have hI : iIndepFun d P := (hi.precomp (g := i) (fun a b h => Nat.add_left_cancel h)).comp
      (fun k x => θ^(i k)*x) (fun _ => by fun_prop)
    have h2 (k : ℕ) : MemLp (d k) 2 P := ((hl _).memLp (memLp_id_gaussianReal 2)).const_mul _
    have h0 (k : ℕ) : (∫ ω, d k ω ∂P) = 0 := by
      dsimp only [d]
      rw [integral_const_mul, (hl _).integral_eq, integral_id_gaussianReal, mul_zero]
    have hK := (ProSto.Brownian.kolmogorov_partial_sum_maximal P d hd hI h2 h0 M c hc).1
    have hS (j : ℕ) : ProSto.Brownian.centeredIncrementPartialSum d j =
        gaussianARExamTail θ ε n (j+1) := by
      funext ω
      have hT := (gaussian_ar_tail_shifted_martingale P θ ε hm hi hl n).1 (j+1) ω
      rw [hT, Finset.sum_Ico_eq_sum_range, show n+(j+1)+1-(n+1)=j+1 by omega]
      simp [ProSto.Brownian.centeredIncrementPartialSum, Finset.sum_apply, d, i]
    have hsub : {ω | ∃ k ≤ M+1, c ≤ |gaussianARExamTail θ ε n k ω|} ⊆
        {ω | ∃ k ≤ M, c ≤ |ProSto.Brownian.centeredIncrementPartialSum d k ω|} := by
      rintro ω ⟨k,hk,hh⟩
      cases k with
      | zero => simp [gaussianARExamTail, hc.not_ge] at hh
      | succ j => exact ⟨j, by omega, hS j ▸ hh⟩
    refine (measure_mono hsub).trans (hK.trans_eq ?_)
    rw [hS M, tail_second_moment P θ ε hi hl n (M+1)]

def gaussianARTailEnergy (θ : ℝ) (n : ℕ) : ℝ := |θ|^(2*(n+1)) / (1-|θ|^2)

private theorem tail_energy_hasSum (θ : ℝ) (hθ : |θ| < 1) (n : ℕ) :
    HasSum (fun k : ℕ => |θ|^(2*(n+1+k))) (gaussianARTailEnergy θ n) := by
  have hq : ‖|θ|^2‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |θ|), sq_abs] using
      (sq_lt_one_iff_abs_lt_one θ).mpr hθ
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (|θ|^(2*(n+1)))
  simpa only [Nat.mul_add, pow_add, pow_mul, gaussianARTailEnergy, div_eq_mul_inv] using h

private theorem finite_energy_le_tail (θ : ℝ) (hθ : |θ| < 1) (n M : ℕ) :
    ∑ j ∈ Finset.Ico (n+1) (n+M+1), |θ|^(2*j) ≤ gaussianARTailEnergy θ n := by
  rw [Finset.sum_Ico_eq_sum_range, show n+M+1-(n+1)=M by omega]
  rw [← (tail_energy_hasSum θ hθ n).tsum_eq]
  exact (tail_energy_hasSum θ hθ n).summable.sum_le_tsum _ (fun k _ => by positivity)

/-- Monotone union over finite time horizons bounds crossing at any integer
time, with the original geometric tail and without a maximal constant loss. -/
theorem gaussian_ar_tail_any_crossing {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) (c : ℝ) (hc : 0<c) :
    P {ω | ∃ k, c ≤ |gaussianARExamTail θ ε n k ω|} ≤
      ENNReal.ofReal (gaussianARTailEnergy θ n / c^2) := by
  let A := fun M : ℕ => {ω | ∃ k ≤ M, c ≤ |gaussianARExamTail θ ε n k ω|}
  have hmono : Monotone A := fun M N h ω ⟨k,hk,hh⟩ => ⟨k,hk.trans h,hh⟩
  have hUnion : {ω | ∃ k, c ≤ |gaussianARExamTail θ ε n k ω|} = ⋃ M, A M := by
    ext ω
    constructor
    · rintro ⟨k,hk⟩
      exact mem_iUnion.mpr ⟨k,k,le_rfl,hk⟩
    · intro h
      obtain ⟨M,k,_,hk⟩ := mem_iUnion.mp h
      exact ⟨k,hk⟩
  rw [hUnion, hmono.measure_iUnion]
  refine iSup_le fun M => (gaussian_ar_tail_finite_maximal P θ ε hm hi hl n M c hc).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hc)]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (finite_energy_le_tail θ hθ n M) (sq_nonneg _))

/-- Closed threshold for the genuine supremum, including paths on which
the supremum is approached without being attained. -/
theorem gaussian_ar_tail_infinite_maximal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) (c : ℝ) (hc : 0<c) :
    P {ω | ENNReal.ofReal c ≤ ⨆ k, ENNReal.ofReal |gaussianARExamTail θ ε n k ω|} ≤
      ENNReal.ofReal (gaussianARTailEnergy θ n / c^2) := by
  let E := {ω | ENNReal.ofReal c ≤ ⨆ k, ENNReal.ofReal |gaussianARExamTail θ ε n k ω|}
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (gaussianARTailEnergy θ n / t^2))
      (𝓝[<] c) (𝓝 (ENNReal.ofReal (gaussianARTailEnergy θ n / c^2))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hc.ne'))).continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc)] with t htc ht
  refine (measure_mono (μ := P) ?_).trans (gaussian_ar_tail_any_crossing P θ hθ ε hm hi hl n t ht)
  intro ω hw
  have hlt : ENNReal.ofReal t < ⨆ k, ENNReal.ofReal |gaussianARExamTail θ ε n k ω| :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr htc).trans_le hw
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp hlt
  exact ⟨k, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hk |>.le⟩

/-- Both forms of the printed infinite-horizon right-hand side, with the
closed threshold ε and with the first summand at time n+1. -/
theorem gaussian_ar_tail_infinite_geometric_display {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) (c : ℝ) (hc : 0<c) :
    P {ω | ENNReal.ofReal c ≤ ⨆ k, ENNReal.ofReal |gaussianARExamTail θ ε n k ω|} ≤
      ENNReal.ofReal ((1/c^2)* ∑' k : ℕ, |θ|^(2*(n+1+k))) ∧
    ((1/c^2)* ∑' k : ℕ, |θ|^(2*(n+1+k))) = |θ|^(2*(n+1))/(c^2*(1-|θ|^2)) := by
  rw [(tail_energy_hasSum θ hθ n).tsum_eq]
  constructor
  · simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
      gaussian_ar_tail_infinite_maximal P θ hθ ε hm hi hl n c hc
  · simp only [gaussianARTailEnergy, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem tail_energy_summable (θ : ℝ) (hθ : |θ|<1) :
    Summable (gaussianARTailEnergy θ) := by
  have hs := (tail_energy_hasSum θ hθ 0).summable
  change Summable (fun n : ℕ => |θ|^(2*(n+1))/(1-|θ|^2))
  have hh : (fun k : ℕ => |θ|^(2*(0+1+k))) = (fun k : ℕ => |θ|^(2*(k+1))) := by
    funext k
    rw [zero_add, Nat.add_comm 1 k]
  rw [hh] at hs
  exact hs.div_const (1-|θ|^2)

/-- First Borel–Cantelli applied to the closed-supremum bad events. For
each positive threshold there is eventually a strict bound simultaneously
over every future time. -/
theorem gaussian_ar_tail_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (c : ℝ) (hc : 0<c) :
    (∑' n, P {ω | ENNReal.ofReal c ≤ ⨆ k, ENNReal.ofReal |gaussianARExamTail θ ε n k ω|}) < ∞ ∧
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k, |gaussianARExamTail θ ε n k ω| < c := by
  have hs := (tail_energy_summable θ hθ).div_const (c^2)
  have hbound := (ENNReal.tsum_le_tsum (fun n => gaussian_ar_tail_infinite_maximal
    P θ hθ ε hm hi hl n c hc)).trans_lt hs.tsum_ofReal_ne_top.lt_top
  refine ⟨hbound, ?_⟩
  filter_upwards [ae_eventually_notMem hbound.ne] with ω hω
  filter_upwards [hω] with n hn
  intro k
  have hlt : (⨆ j, ENNReal.ofReal |gaussianARExamTail θ ε n j ω|) < ENNReal.ofReal c :=
    lt_of_not_ge hn
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp
    ((le_iSup (fun j => ENNReal.ofReal |gaussianARExamTail θ ε n j ω|) k).trans_lt hlt)

/-- The countable intersection over thresholds 1/(r+1) produces a single
full-measure event of Cauchy paths, hence convergence by completeness. -/
theorem gaussian_ar_tail_cauchy_via_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => gaussianARExamWeighted θ ε n ω) ∧
      ∃ z : ℝ, Tendsto (fun n => gaussianARExamWeighted θ ε n ω) atTop (𝓝 z) := by
  let c := fun r : ℕ => 1 / ((r:ℝ)+1)
  have hc (r : ℕ) : 0<c r := by dsimp [c]; positivity
  filter_upwards [ae_all_iff.mpr (fun r => (gaussian_ar_tail_borel_cantelli
    P θ hθ ε hm hi hl (c r) (hc r)).2)] with ω hω
  suffices h : CauchySeq (fun n => gaussianARExamWeighted θ ε n ω) from
    ⟨h,cauchySeq_tendsto_of_complete h⟩
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hω r)
  refine ⟨N, fun i hi j hj => ?_⟩
  have h1 := hN N le_rfl (i-N)
  have h2 := hN N le_rfl (j-N)
  simp only [gaussianARExamTail, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj, c] at h1 h2
  rw [Real.dist_eq]
  have ht := abs_sub_le (gaussianARExamWeighted θ ε i ω) (gaussianARExamWeighted θ ε N ω)
    (gaussianARExamWeighted θ ε j ω)
  rw [abs_sub_comm (gaussianARExamWeighted θ ε N ω) (gaussianARExamWeighted θ ε j ω)] at ht
  linarith

/-- The alternative proof uses the expectation of the maximum, monotone
convergence of the finite maxima, and the vanishing geometric tail. It
does not use a Borel–Cantelli estimate or assume path convergence. -/
theorem gaussian_ar_tail_expectation_of_maximum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : |θ|<1) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let Y := gaussianARExamWeighted θ ε
    (∀ n, (∫⁻ ω, ⨆ k, ENNReal.ofReal (|gaussianARExamTail θ ε n k ω|^2) ∂P) ≤
      4 * ENNReal.ofReal (gaussianARTailEnergy θ n)) ∧
    (∀ᵐ ω ∂P, ∃ z : ℝ, Tendsto (fun j => Y j ω) atTop (𝓝 z)) := by
  intro Y
  let F := Filtration.natural ε (fun k => (hm k).stronglyMeasurable)
  have hM := (gaussian_ar_weighted_martingale_cauchy_bounded P θ ε hm hi hl).1
  have h2 := gaussian_ar_weighted_memLp P θ ε hl
  have bound (n : ℕ) : (∫⁻ ω, shiftedTailRawMaxSq Y n ω ∂P) ≤ 4 * ENNReal.ofReal (gaussianARTailEnergy θ n) := by
    have hD := martingaleShiftedTail_doob_p2 F Y hM h2 n
    have heq (ω : Ω) := iSup_shiftedTailFiniteMaximumMoment_eq_rawSup
      (fun k ω => |Y (n+k) ω-Y n ω|) ω (fun _ => abs_nonneg _)
    simp_rw [heq] at hD
    refine hD.trans (mul_le_mul_right (iSup_le ?_) _)
    intro k
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.rpow_two, sq_abs]
    exact (tail_second_moment P θ ε hi hl n k).trans_le (finite_energy_le_tail θ hθ n k)
  have hYm (k : ℕ) : Measurable (Y k) := (hM.stronglyMeasurable k).mono (F.le k) |>.measurable
  constructor
  · intro n
    simpa [shiftedTailRawMaxSq, gaussianARExamTail, Y] using bound n
  · have ho (n : ℕ) : (∫⁻ ω, martingaleTailOscillationSq Y n ω ∂P) ≤
        16 * ENNReal.ofReal (gaussianARTailEnergy θ n) := by
      have h := lintegral_martingaleTailOscillationSq_le P Y hYm n
      simp_rw [martingaleTailMaxSq_eq_shiftedRaw] at h
      calc
        _ ≤ _ := h
        _ ≤ 4 * (4 * ENNReal.ofReal (gaussianARTailEnergy θ n)) := by gcongr; exact bound n
        _ = _ := by ring
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tail_energy_summable θ hθ).tendsto_atTop_zero
    have hlim : Tendsto (fun n => 16 * ENNReal.ofReal (gaussianARTailEnergy θ n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := (16:ℝ≥0∞)) he (Or.inr (by norm_num))
    exact (ae_cauchySeq_of_tailOscillation_lintegral_tendsto_zero P Y hYm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ho)).mono
        fun ω hw => cauchySeq_tendsto_of_complete hw

end ProSto.Gaussian
