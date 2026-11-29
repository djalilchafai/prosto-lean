import ProSto.Martingales.DoobPositiveSupermartingaleTruncation
import ProSto.Martingales.DoobPositiveSupermartingaleStoppedMartingale
import ProSto.Martingales.DoobPositiveSupermartingaleStoppedL2
import ProSto.Martingales.L2MartingaleTailEnergyControl

/-!
# Second-moment estimate with almost-sure source bounds

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1760–1777.
This assembly uses the source threshold `T_R`, the stopped martingale theorem,
the stopped Doob-decomposition energy estimate, and the Hilbert-space
orthogonality identity. The finite-horizon conclusion is
`E[(M_{n∧T_R})²] ≤ 1`. The later passage `R → ∞` and Fatou argument are not
part of this module.

The original decomposition, almost-sure range `0 ≤ Y ≤ 1`, and almost-sure
monotonicity of the drift are the source contracts. Adaptation and
predictability are retained pointwise. The stopped drift increment's
measurability is proved below by splitting on `T_R ≤ k`; L² inputs are derived
from the a.e. bounds and probability measure.
-/

open MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace ProSto.Martingales

private theorem doobPositiveStoppedProcess_eq_custom
    {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) :
    MeasureTheory.stoppedProcess X T n =
      fun ω => X (min n (WithTop.untopD n (T ω))) ω := by
  funext ω
  change X (min (n : WithTop ℕ) (T ω)).untopA ω =
    X (min n (WithTop.untopD n (T ω))) ω
  cases hT : T ω with
  | top =>
      rw [min_eq_left (le_top : (n : WithTop ℕ) ≤ ⊤)]
      have hco : (↑n : WithTop ℕ).untopA = n := by
        calc
          (↑n : WithTop ℕ).untopA = (↑n : WithTop ℕ).untop WithTop.coe_ne_top :=
            WithTop.untopA_eq_untop WithTop.coe_ne_top
          _ = n := WithTop.untop_coe (n : ℕ)
      rw [hco]
      simp [WithTop.untopD_top]
  | coe t =>
      change X (min (n : WithTop ℕ) (↑t : WithTop ℕ)).untopA ω =
        X (min n (WithTop.untopD n (↑t : WithTop ℕ))) ω
      by_cases hnt : n ≤ t
      · rw [min_eq_left (show (n : WithTop ℕ) ≤ (t : WithTop ℕ) by exact_mod_cast hnt)]
        have hco : (↑n : WithTop ℕ).untopA = n := by
          calc
            (↑n : WithTop ℕ).untopA = (↑n : WithTop ℕ).untop WithTop.coe_ne_top :=
              WithTop.untopA_eq_untop WithTop.coe_ne_top
            _ = n := WithTop.untop_coe (n : ℕ)
        rw [hco]
        change X n ω = X (min n t) ω
        simp [Nat.min_eq_left hnt]
      · have htn : t ≤ n := Nat.le_of_not_ge hnt
        rw [min_eq_right (show (t : WithTop ℕ) ≤ (n : WithTop ℕ) by exact_mod_cast htn)]
        have hco : (↑t : WithTop ℕ).untopA = t := by
          calc
            (↑t : WithTop ℕ).untopA = (↑t : WithTop ℕ).untop WithTop.coe_ne_top :=
              WithTop.untopA_eq_untop WithTop.coe_ne_top
            _ = t := WithTop.untop_coe (t : ℕ)
        rw [hco]
        change X t ω = X (min n t) ω
        simp [Nat.min_eq_right htn]

/-- The stopped drift increment at step `k` is the original increment on
`{T_R > k}` and zero on `{T_R ≤ k}`. This is the finite-time case split that
proves predictability of the stopped drift. -/
private theorem doobPositiveStoppedDrift_increment_eq_indicator
    {Ω : Type*} (A : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (k : ℕ) :
    (fun ω => A (min (k + 1) (WithTop.untopD (k + 1) (T ω))) ω -
      A (min k (WithTop.untopD k (T ω))) ω) =
    Set.indicator {ω | ¬ T ω ≤ k}
      (fun ω => A (k + 1) ω - A k ω) := by
  funext ω
  cases hT : T ω with
  | top =>
      simp only [WithTop.untopD_top, Nat.min_self]
      have hTop : ¬ T ω ≤ (k : WithTop ℕ) := by simp [hT]
      simp [Set.indicator, hTop]
  | coe t =>
      simp only [WithTop.untopD_coe, Set.indicator_apply, Set.mem_ofPred_eq]
      simp only [hT]
      change A (min (k + 1) t) ω - A (min k t) ω =
        if ¬ (↑t : WithTop ℕ) ≤ (k : WithTop ℕ) then
          A (k + 1) ω - A k ω else 0
      by_cases htk : t ≤ k
      · have htks : t ≤ k + 1 := le_trans htk (Nat.le_succ k)
        rw [Nat.min_eq_right htks, Nat.min_eq_right htk]
        have hnot : ¬ k < t := by omega
        simp [hnot]
      · have hklt : k < t := Nat.lt_of_not_ge htk
        have hkle : k + 1 ≤ t := by omega
        simp [htk, Nat.min_eq_left hkle, Nat.min_eq_left (Nat.le_of_lt hklt)]

/-- Finite-horizon source assembly of the energy argument for `doobsurmartpos`.
The Doob decomposition and its source estimates are explicit; all three
stopped-process lemmas in the proof are applied, and no stopped martingale or
energy conclusion is assumed. -/
theorem doobPositiveDriftStoppedSecondMoment_le_one_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y M A : ℕ → Ω → ℝ) (R : ℝ) (n : ℕ)
    (hR : 0 ≤ R)
    (hM : Martingale M ℱ μ)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ᵐ ω ∂μ, Monotone (fun k => A k ω))
    (hYrange : ∀ k, 0 ≤ᵐ[μ] Y k ∧ Y k ≤ᵐ[μ] 1) :
    ∫ ω, (doobPositiveMartingaleStoppedAt M
      (doobPositiveDriftTruncationTime A R) n ω) ^ 2 ∂μ ≤ 1 := by
  classical
  let T := doobPositiveDriftTruncationTime A R
  let Ystop : ℕ → Ω → ℝ :=
    fun j ω => Y (min j (WithTop.untopD j (T ω))) ω
  let Mstop : ℕ → Ω → ℝ :=
    fun j ω => doobPositiveMartingaleStoppedAt M T j ω
  let Astop : ℕ → Ω → ℝ :=
    fun j ω => doobPositiveDriftStoppedAt A T j ω
  have hYrangeAll : ∀ᵐ ω ∂μ, ∀ k, (0 : ℝ) ≤ Y k ω ∧ Y k ω ≤ (1 : ℝ) :=
    ae_all_iff.mpr fun k => by
      filter_upwards [(hYrange k).1, (hYrange k).2] with ω hlo hhi
      exact ⟨hlo, hhi⟩
  have hT : IsStoppingTime ℱ T := by
    dsimp [T]
    exact doobPositiveDriftTruncationTime_isStoppingTime ℱ A R hAadapted
  have hA0meas : StronglyMeasurable[ℱ 0] (A 0) := by
    have heq : A 0 = fun _ : Ω => (0 : ℝ) := funext hA0
    rw [heq]
    exact stronglyMeasurable_const
  have hAstrong : StronglyAdapted ℱ A := by
    intro k
    cases k with
    | zero => exact hA0meas
    | succ k => exact (hAadapted k).mono (ℱ.mono (by omega))
  have hAincrementAdapted (k : ℕ) :
      StronglyMeasurable[ℱ k] (fun ω => A (k + 1) ω - A k ω) := by
    exact (hAadapted k).sub (hAstrong k)
  have hYstrong : StronglyAdapted ℱ Y := hYadapted
  have hYbaseL2 (k : ℕ) : MemLp (Y k) 2 μ := by
    exact MemLp.of_bound (μ := μ) (p := 2)
      ((hYadapted k).mono (ℱ.le k)).aestronglyMeasurable 1 <| by
        filter_upwards [(hYrange k).1, (hYrange k).2] with ω hlo hhi
        change (0 : ℝ) ≤ Y k ω at hlo
        change Y k ω ≤ (1 : ℝ) at hhi
        simp only [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hlo], hhi⟩
  have hYstopAdapted : StronglyAdapted ℱ Ystop := by
    have hs := hYstrong.stoppedProcess_of_discrete hT
    intro k
    have hk := hs k
    rw [doobPositiveStoppedProcess_eq_custom Y T k] at hk
    simpa [Ystop, doobPositiveDriftStoppedAt] using hk
  have hAstopAdapted : StronglyAdapted ℱ Astop := by
    have hs := hAstrong.stoppedProcess_of_discrete hT
    intro k
    have hk := hs k
    rw [doobPositiveStoppedProcess_eq_custom A T k] at hk
    simpa [Astop, doobPositiveDriftStoppedAt] using hk
  have hYstopL2 (k : ℕ) : MemLp (Ystop k) 2 μ := by
    have hs := MeasureTheory.memLp_stoppedProcess hT hYbaseL2 k
    rw [doobPositiveStoppedProcess_eq_custom Y T k] at hs
    simpa [Ystop, doobPositiveDriftStoppedAt] using hs
  have hMstopMartingale : Martingale Mstop ℱ μ := by
    dsimp [Mstop, T]
    exact doobPositiveDriftStoppedMartingale ℱ M A hM R hAadapted
  have hMstopAdapted : StronglyAdapted ℱ Mstop := hMstopMartingale.stronglyAdapted
  have hMstopBound (k : ℕ) : ∀ᵐ ω ∂μ, ‖Mstop k ω‖ ≤ 1 + R := by
    filter_upwards [hAmono, hYrangeAll] with ω hAmonoω hYω
    let j : ℕ := min k (WithTop.untopD k (T ω))
    have hAstopNonneg : 0 ≤ A j ω := by
      have hmono := hAmonoω (show 0 ≤ j by omega)
      change A 0 ω ≤ A j ω at hmono
      rw [hA0 ω] at hmono
      exact hmono
    have hAstopBound : A j ω ≤ R := by
      change doobPositiveDriftStoppedAt A
        (doobPositiveDriftTruncationTime A R) k ω ≤ R
      exact doobPositiveDriftStoppedAt_le A R hR hA0 k ω
    have hYstopLo := (hYω j).1
    have hYstopHi := (hYω j).2
    have hY0Lo := (hYω 0).1
    have hY0Hi := (hYω 0).2
    have hMidentity : Mstop k ω = Y j ω - Y 0 ω - A j ω := by
      dsimp [Mstop, doobPositiveMartingaleStoppedAt]
      change M (min k (WithTop.untopD k (T ω))) ω =
        Y (min k (WithTop.untopD k (T ω))) ω - Y 0 ω -
          A (min k (WithTop.untopD k (T ω))) ω
      have h := hDecomp (min k (WithTop.untopD k (T ω))) ω
      linarith
    rw [Real.norm_eq_abs]
    rw [hMidentity]
    apply (abs_le).2
    constructor <;> nlinarith [hAstopNonneg, hAstopBound,
      hYstopLo, hYstopHi, hY0Lo, hY0Hi, hR]
  have hMstopL2 (k : ℕ) : MemLp (Mstop k) 2 μ := by
    exact MemLp.of_bound (μ := μ) (p := 2)
      ((hMstopAdapted k).mono (ℱ.le k)).aestronglyMeasurable (1 + R) (hMstopBound k)
  have hAstopRange (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ Astop k ω ∧ Astop k ω ≤ R := by
    filter_upwards [hAmono] with ω hmono
    constructor
    · have hmono : ∀ j, A 0 ω ≤ A j ω := by
        intro j
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact le_trans ih (hmono (show j ≤ j + 1 by omega))
      have hidx : 0 ≤ min k (WithTop.untopD k (T ω)) := Nat.zero_le _
      rw [hA0 ω] at hmono
      exact hmono _
    · dsimp [Astop, T, doobPositiveDriftStoppedAt]
      exact doobPositiveDriftStoppedAt_le A R hR hA0 k ω
  have hAstopL2 (k : ℕ) : MemLp (Astop k) 2 μ := by
    exact MemLp.of_bound (μ := μ) (p := 2)
      ((hAstopAdapted k).mono (ℱ.le k)).aestronglyMeasurable R <| by
        filter_upwards [hAstopRange k] with ω hω
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hAstopMono (k : ℕ) : Astop k ≤ᵐ[μ] Astop (k + 1) := by
    filter_upwards [hAmono] with ω hmono
    dsimp [Astop, doobPositiveDriftStoppedAt]
    have hidx : min k (WithTop.untopD k (T ω)) ≤
        min (k + 1) (WithTop.untopD (k + 1) (T ω)) := by
      cases hTω : T ω with
      | top => simp
      | coe t =>
          change min k t ≤ min (k + 1) t
          exact min_le_min (by omega) le_rfl
    exact hmono hidx
  have hStoppedAPredictable (k : ℕ) :
      StronglyMeasurable[ℱ k]
        (fun ω => Astop (k + 1) ω - Astop k ω) := by
    have hEvent : MeasurableSet[ℱ k] {ω | ¬ T ω ≤ k} :=
      (hT k).compl
    have hIncrement : StronglyMeasurable[ℱ k]
        (fun ω => A (k + 1) ω - A k ω) := hAincrementAdapted k
    have hIndicator := hIncrement.indicator hEvent
    have hEq : (fun ω => Astop (k + 1) ω - Astop k ω) =
        Set.indicator {ω | ¬ T ω ≤ k}
          (fun ω => A (k + 1) ω - A k ω) := by
      funext ω
      dsimp [Astop, T, doobPositiveDriftStoppedAt]
      exact congrFun (doobPositiveStoppedDrift_increment_eq_indicator A
        (doobPositiveDriftTruncationTime A R) k) ω
    exact hEq ▸ hIndicator
  have hStoppedDecomp (k : ℕ) :
      Ystop k =ᵐ[μ] fun ω => Ystop 0 ω + Mstop k ω + Astop k ω := by
    filter_upwards with ω
    dsimp [Ystop, Mstop, Astop, T]
    have h := doobPositiveStoppedDecomposition Y M A R k ω hDecomp
    simpa [doobPositiveDriftStoppedAt, doobPositiveMartingaleStoppedAt,
      WithTop.untopD] using h
  have hYstopNonneg (k : ℕ) : 0 ≤ᵐ[μ] Ystop k := by
    filter_upwards [hYrangeAll] with ω hYω
    simpa [Ystop, doobPositiveDriftStoppedAt] using
      (hYω (min k (WithTop.untopD k (T ω)))).1
  have hYstopLeOne (k : ℕ) : Ystop k ≤ᵐ[μ] 1 := by
    filter_upwards [hYrangeAll] with ω hYω
    simpa [Ystop, doobPositiveDriftStoppedAt] using
      (hYω (min k (WithTop.untopD k (T ω)))).2
  have hEnergy := stopped_martingale_increment_energy_le_one ℱ
    Ystop Mstop Astop n hMstopMartingale hStoppedDecomp hYstopAdapted
    hStoppedAPredictable hAstopMono hYstopNonneg hYstopLeOne
    hYstopL2 hMstopL2 hAstopL2
  have hMzero : ∀ ω, M 0 ω = 0 := by
    intro ω
    have h := hDecomp 0 ω
    rw [hA0 ω] at h
    linarith
  have hMstopZero : ∀ ω, Mstop 0 ω = 0 := by
    intro ω
    change M (min 0 (WithTop.untopD 0 (T ω))) ω = 0
    simp [hMzero]
  let L2stop := martingaleL2Class Mstop hMstopL2
  let e := martingaleIncrementEnergy L2stop
  have hMomentClass :
      @inner ℝ (Lp ℝ 2 μ) _ (L2stop n - L2stop 0) (L2stop n - L2stop 0) =
        ∫ ω, (Mstop n ω - Mstop 0 ω) ^ 2 ∂μ := by
    have h := martingaleL2Class_sub_norm_sq_eq_integral_sq Mstop hMstopL2 n 0
    rw [← real_inner_self_eq_norm_sq] at h
    exact h
  have hMoment :
      ∫ ω, (Mstop n ω) ^ 2 ∂μ =
        @inner ℝ (Lp ℝ 2 μ) _ (L2stop n - L2stop 0) (L2stop n - L2stop 0) := by
    calc
      ∫ ω, (Mstop n ω) ^ 2 ∂μ =
          ∫ ω, (Mstop n ω - Mstop 0 ω) ^ 2 ∂μ := by
            apply integral_congr_ae
            filter_upwards [Filter.Eventually.of_forall hMstopZero] with ω hω
            simp [hω]
      _ = _ := hMomentClass.symm
  have hVariance := martingaleL2_tailVariance ℱ Mstop hMstopMartingale
    hMstopL2 0 n
  have hIncrement (k : ℕ) :
      e k = ∫ ω, (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ := by
    calc
      e k = @inner ℝ (Lp ℝ 2 μ) _
          (L2stop (k + 1) - L2stop k) (L2stop (k + 1) - L2stop k) := rfl
      _ = ∫ ω, (Mstop (k + 1) ω - Mstop k ω) *
          (Mstop (k + 1) ω - Mstop k ω) ∂μ :=
        martingaleL2Increment_inner_eq_integral Mstop hMstopL2 k k
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
  have hEnergySum :
      (∑ k ∈ Finset.range n, e k) =
        ∫ ω, ∑ k ∈ Finset.range n,
          (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ := by
    calc
      _ = ∑ k ∈ Finset.range n,
          ∫ ω, (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hIncrement k
      _ = _ := (integral_finsetSum (s := Finset.range n)
        (f := fun k ω => (Mstop (k + 1) ω - Mstop k ω) ^ 2)
        (fun k hk =>
          ((hMstopL2 (k + 1)).sub (hMstopL2 k)).integrable_sq)).symm
  have hIndex :
      (∑ k ∈ Finset.Ico 0 n, e k) = ∑ k ∈ Finset.range n, e k := by
    simp [Nat.Ico_zero_eq_range]
  calc
    ∫ ω, (Mstop n ω) ^ 2 ∂μ =
        @inner ℝ (Lp ℝ 2 μ) _ (L2stop n - L2stop 0) (L2stop n - L2stop 0) :=
      hMoment
    _ = ∑ k ∈ Finset.Ico 0 n, e k := by
      simpa [L2stop, e] using hVariance
    _ = ∑ k ∈ Finset.range n, e k := hIndex
    _ = ∫ ω, ∑ k ∈ Finset.range n,
          (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ := hEnergySum
    _ ≤ 1 := hEnergy

end ProSto.Martingales
