import ProSto.Brownian.MBSLLNDyadicDoobIndexBridge
import ProSto.Brownian.MBSLLNGridDoobBound
import ProSto.Martingales.DoobFiniteMaximumPremises
import ProSto.Martingales.AbsoluteValueSubmartingale

/-!
# Uniform second-moment estimate on each finite dyadic grid

Source: `ch-brownien.tex:868–879`.  This combines the finite-grid Doob bound
with the explicit alignment `B(T_k)=M_{k-1}` and the lower endpoint
`T_k≥2^n`.  The result is the uniform `8/2^n` estimate for each finite grid;
the increasing-grid identification with the full rational supremum and its
monotone-convergence passage are separate.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option linter.style.haveILetI false

namespace ProSto.Brownian

noncomputable section

theorem dyadicGridBlockSup_lintegral_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n m : ℕ) :
    ∫⁻ ω, dyadicGridBlockSup hB n m ω ∂P ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n) := by
  haveI : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let t : ℕ → ℝ≥0 := dyadicBlockGridTime n m
  let Bm : ℝ≥0 → Ω → ℝ := brownianMeasurableModification hB
  let d : ℕ → Ω → ℝ := fun k ω => Bm (t (k + 1)) ω - Bm (t k) ω
  let M : ℕ → Ω → ℝ := centeredIncrementPartialSum d
  let N : ℕ := 2 ^ m
  let b : ℝ≥0 := (2 : ℝ≥0) ^ (n + 1)
  let a : ℝ := (2 : ℝ≥0) ^ n
  let R : Ω → ℝ := ProSto.Martingales.doobFiniteMaximum
    (fun j ω => |M j ω|) N
  have ht : Monotone t := monotone_dyadicBlockGridTime n m
  have hStart : t 0 = 0 := dyadicBlockGridTime_zero n m
  have hEnd : t (N + 1) = b := by
    have hmono := monotone_dyadicBlockGridTime n m (Nat.le_succ N)
    have hleft : t N = b := by
      dsimp [N, b, t]
      exact dyadicBlockGridTime_terminal n m
    have hle : t (N + 1) ≤ b := by
      dsimp [t, b]
      exact dyadicBlockGridTime_le_terminal n m (N + 1)
    exact le_antisymm hle (hleft ▸ hmono)
  have hGridDoob : ∫ ω, R ω ^ 2 ∂P ≤ 4 * (b : ℝ) := by
    simpa [R, M, d, t, Bm, N, b] using
      brownian_grid_doob_l2_bound hB t ht hStart N b hEnd
  have hPathMeas : Measurable (fun ω (s : ℝ≥0) => Bm s ω) :=
    measurable_brownianMeasurableModification_path hB
  have hMart : Martingale M (Filtration.natural d (fun k =>
      ((measurable_pi_iff.mp hPathMeas (t (k + 1))).sub
        (measurable_pi_iff.mp hPathMeas (t k))).stronglyMeasurable)) P := by
    simpa [M, d, Bm] using brownian_grid_increment_sums_martingale
      (B := Bm) (hB := brownianMeasurableModification_isPreBrownian hB)
      t ht hPathMeas
  let ℱ := Filtration.natural d (fun k =>
      ((measurable_pi_iff.mp hPathMeas (t (k + 1))).sub
        (measurable_pi_iff.mp hPathMeas (t k))).stronglyMeasurable)
  have hTerminalMemLp : MemLp (fun ω => Bm (t (N + 1)) ω - Bm (t 0) ω) 2 P :=
    (brownianModification_memLp_two hB (t (N + 1))).sub
      (brownianModification_memLp_two hB (t 0))
  have hMoment : Integrable (fun ω => M N ω ^ 2) P := by
    apply hTerminalMemLp.integrable_sq.congr
    filter_upwards with ω
    change (Bm (t (N + 1)) ω - Bm (t 0) ω) ^ 2 =
      centeredIncrementPartialSum d N ω ^ 2
    rw [brownian_grid_partial_sum_eq_terminal_sub_initial (B := Bm) t N]
  have hAbsIntegrable : ∀ j, Integrable (fun ω => |M j ω|) P :=
    fun j => (hMart.integrable j).abs
  have hAbsSub : Submartingale (fun j ω => |M j ω|) ℱ P :=
    ProSto.Martingales.abs_of_martingale_is_submartingale P ℱ M hMart hAbsIntegrable
  have hAbsNonneg : ∀ j, 0 ≤ᵐ[P] fun ω => |M j ω| := by
    intro j
    filter_upwards with ω
    exact abs_nonneg _
  have hAbsMoment : Integrable (fun ω => |M N ω| ^ 2) P := by
    apply hMoment.congr
    filter_upwards with ω
    rw [sq_abs]
  have hAbsMomentR : Integrable (fun ω => |M N ω| ^ (2 : ℝ)) P := by
    convert hAbsMoment using 1
    funext ω
    exact Real.rpow_natCast _ 2
  have hRMemLp : MemLp R 2 P := by
    convert (ProSto.Martingales.doob_finite_maximum_memLp P ℱ
      (fun j ω => |M j ω|) hAbsSub hAbsNonneg 2 (by norm_num) N hAbsMomentR) using 1
    norm_num [R]
  have hRIntegrable : Integrable (fun ω => R ω ^ 2) P := hRMemLp.integrable_sq
  have hRNonneg : ∀ ω, 0 ≤ R ω := by
    intro ω
    change 0 ≤ ProSto.Martingales.doobFiniteMaximum (fun j ω => |M j ω|) N ω
    induction N with
    | zero => simp [ProSto.Martingales.doobFiniteMaximum]
    | succ j ih =>
        exact le_trans ih (le_max_left _ _)
  have ha : 0 < a := by positivity
  have hScaledInt : Integrable (fun ω => (R ω / a) ^ 2) P := by
    have hEq : (fun ω => (R ω / a) ^ 2) = fun ω => a⁻¹ ^ 2 * R ω ^ 2 := by
      funext ω
      simp only [div_eq_mul_inv, mul_pow]
      ring
    rw [hEq]
    exact hRIntegrable.const_mul _
  have hScaledNonneg : ∀ᵐ ω ∂P, 0 ≤ (R ω / a) ^ 2 := by
    filter_upwards with ω
    exact sq_nonneg _
  have hScaledIntegral : ∫ ω, (R ω / a) ^ 2 ∂P =
      a⁻¹ ^ 2 * ∫ ω, R ω ^ 2 ∂P := by
    have hEq : (fun ω => (R ω / a) ^ 2) = fun ω => a⁻¹ ^ 2 * R ω ^ 2 := by
      funext ω
      simp only [div_eq_mul_inv, mul_pow]
      ring
    rw [hEq, integral_const_mul]
  have hScaledBound : ∫ ω, (R ω / a) ^ 2 ∂P ≤ 8 / a := by
    rw [hScaledIntegral]
    calc
      a⁻¹ ^ 2 * ∫ ω, R ω ^ 2 ∂P ≤ a⁻¹ ^ 2 * (4 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hGridDoob (sq_nonneg _)
      _ = 8 / a := by
        dsimp [a, b]
        rw [pow_succ]
        field_simp
        ring
  have hScaledLintegral :
      ∫⁻ ω, ENNReal.ofReal ((R ω / a) ^ 2) ∂P ≤ ENNReal.ofReal (8 / a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hScaledInt hScaledNonneg]
    exact ENNReal.ofReal_le_ofReal hScaledBound
  have hPointwise : ∀ᵐ ω ∂P,
      dyadicGridBlockSup hB n m ω ≤ ENNReal.ofReal ((R ω / a) ^ 2) := by
    have hEach : ∀ᵐ ω ∂P, ∀ k : ℕ, k ≤ N →
        dyadicGridBlockValue hB n m k ω ≤ ENNReal.ofReal ((R ω / a) ^ 2) :=
      ae_all_iff.2 fun k => by
        by_cases hkn : k ≤ N
        · by_cases hblock : 2 ^ (m - 1) ≤ k
          · have hkpos : 0 < k := by
              have hOne : 1 ≤ 2 ^ (m - 1) := one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
              omega
            have hAbs := abs_brownian_grid_value_le_doobFiniteMaximum_ae
              hB t hStart N k hkpos hkn
            have htLower : (2 : ℝ≥0) ^ n ≤ t k := by
              by_cases hm : m = 0
              · subst m
                have hkone : k = 1 := by norm_num at hblock hkn; omega
                subst k
                have htEq : dyadicBlockGridTime n 0 1 =
                    (2 : ℝ≥0) ^ (n + 1) := by
                  simpa using dyadicBlockGridTime_terminal n 0
                dsimp [t]
                rw [htEq, pow_succ]
                exact le_mul_of_one_le_right (by positivity) (by norm_num)
              · exact dyadicBlockGridTime_lower_on_block n m k hblock (by omega)
            filter_upwards [hAbs] with ω hω
            have hRnn : 0 ≤ R ω := hRNonneg ω
            have haR : 0 < a := ha
            have htReal : a ≤ (t k : ℝ) := by
              dsimp [a]
              exact_mod_cast htLower
            have htPos : 0 < (t k : ℝ) := lt_of_lt_of_le haR htReal
            have hRatioAbs :
                |Bm (t k) ω / (t k : ℝ)| ≤ R ω / a := by
              rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (t k : ℝ))]
              calc
                |Bm (t k) ω| / (t k : ℝ) ≤ R ω / (t k : ℝ) :=
                  div_le_div_of_nonneg_right (by simpa [Bm] using hω) (by positivity)
                _ ≤ R ω / a := div_le_div_of_nonneg_left hRnn haR htReal
            have hSq : (Bm (t k) ω / (t k : ℝ)) ^ 2 ≤ (R ω / a) ^ 2 := by
              have hY : 0 ≤ R ω / a := div_nonneg hRnn (le_of_lt ha)
              calc
                (Bm (t k) ω / (t k : ℝ)) ^ 2 =
                    |Bm (t k) ω / (t k : ℝ)| ^ 2 := (sq_abs _).symm
                _ ≤ (R ω / a) ^ 2 := by
                  have hsum : 0 ≤ |Bm (t k) ω / (t k : ℝ)| + R ω / a :=
                    add_nonneg (abs_nonneg _) hY
                  have hprod := mul_nonneg
                    (sub_nonneg.mpr hRatioAbs) hsum
                  nlinarith [hprod]
            have hValue := ENNReal.ofReal_le_ofReal hSq
            have hvalue' : dyadicGridBlockValue hB n m k ω ≤
                ENNReal.ofReal ((R ω / a) ^ 2) := by
              simpa [dyadicGridBlockValue, hblock, t, Bm, a] using hValue
            exact fun _ => hvalue'
          · filter_upwards [] with ω
            simp [dyadicGridBlockValue, hblock]
        · filter_upwards [] with ω hk
          exact (False.elim (not_le_of_gt (lt_of_not_ge hkn) hk))
    filter_upwards [hEach] with ω hω
    unfold dyadicGridBlockSup
    apply iSup_le
    intro k
    by_cases hkn : k ≤ N
    · rw [ite_eq_left hkn]
      exact hω k hkn
    · rw [ite_eq_right hkn]
      exact bot_le
  calc
    ∫⁻ ω, dyadicGridBlockSup hB n m ω ∂P ≤
        ∫⁻ ω, ENNReal.ofReal ((R ω / a) ^ 2) ∂P := lintegral_mono_ae hPointwise
    _ ≤ ENNReal.ofReal (8 / (2 : ℝ) ^ n) := by
      simpa [a] using hScaledLintegral

end

end ProSto.Brownian
