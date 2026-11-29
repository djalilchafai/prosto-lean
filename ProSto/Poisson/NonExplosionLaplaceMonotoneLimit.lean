import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The monotone-limit step in the non-explosion Laplace formula

Source: `ch-poisson.tex:1528–1533`. The course first takes expectations in
the finite-history Laplace identity and then passes from `T_{n+1}` and its
finite product to their increasing/decreasing limits. Since both Laplace
weights decrease, this module writes the stated monotone-convergence argument
on their increasing complements `1 - weight`, then subtracts from the total
mass. The finite transform identities remain an explicit input from the
preceding finite-history calculation. The pointwise identification of
`exp(-θ T∞)` with the infimum of the finite weights is proved here by
finite/infinite cases.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- The source Laplace weight on an extended nonnegative time, with value
zero at an infinite time. -/
noncomputable def nonExplosionLaplaceWeight (θ : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ∞ then 0 else ENNReal.ofReal (Real.exp (-θ * t.toReal))

/-- The Laplace weight decreases with the extended nonnegative time. -/
theorem nonExplosionLaplaceWeight_antitone (θ : ℝ) (hθ : 0 ≤ θ)
    {s t : ℝ≥0∞} (hst : s ≤ t) :
    nonExplosionLaplaceWeight θ t ≤ nonExplosionLaplaceWeight θ s := by
  by_cases hs : s = ∞
  · have ht : t = ∞ := top_unique (hs ▸ hst)
    simp [nonExplosionLaplaceWeight, hs, ht]
  · by_cases ht : t = ∞
    · simp [nonExplosionLaplaceWeight, ht]
    · have hreal : s.toReal ≤ t.toReal := ENNReal.toReal_mono ht hst
      simp only [nonExplosionLaplaceWeight, ite_eq_right ht, ite_eq_right hs]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Continuity of the Laplace weight along a sequence converging to a finite
extended time. -/
theorem nonExplosionLaplaceWeight_tendsto_of_tendsto_finite
    {α : Type*} (l : Filter α) (θ : ℝ) {t : α → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ∞) (ht : Filter.Tendsto t l (nhds a)) :
    Filter.Tendsto (fun x => nonExplosionLaplaceWeight θ (t x)) l
      (nhds (nonExplosionLaplaceWeight θ a)) := by
  have hReal : Filter.Tendsto (fun x => (t x).toReal) l (nhds a.toReal) :=
    (ENNReal.continuousAt_toReal ha).tendsto.comp ht
  have hExp : Filter.Tendsto (fun x => Real.exp (-θ * (t x).toReal)) l
      (nhds (Real.exp (-θ * a.toReal))) := by
    have hCont : ContinuousAt (fun r : ℝ => Real.exp (-θ * r)) a.toReal := by
      exact (Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : ℝ => -θ).mul continuous_id)).continuousAt
    exact hCont.tendsto.comp hReal
  have hOfReal : Filter.Tendsto
      (fun x => ENNReal.ofReal (Real.exp (-θ * (t x).toReal))) l
      (nhds (ENNReal.ofReal (Real.exp (-θ * a.toReal)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp
  have hEventually : ∀ᶠ x in l, t x ≠ ∞ := ht.eventually_ne ha
  have hWeight : Filter.Tendsto (fun x => nonExplosionLaplaceWeight θ (t x)) l
      (nhds (ENNReal.ofReal (Real.exp (-θ * a.toReal)))) := by
    apply hOfReal.congr'
    filter_upwards [hEventually] with x hx
    simp [nonExplosionLaplaceWeight, hx]
  have hTarget : nonExplosionLaplaceWeight θ a =
      ENNReal.ofReal (Real.exp (-θ * a.toReal)) := by
    simp [nonExplosionLaplaceWeight, ha]
  simpa [hTarget] using hWeight

/-- The source Laplace weight lies in `[0,1]` for a nonnegative time. -/
theorem nonExplosionLaplaceWeight_le_one (θ : ℝ) (hθ : 0 ≤ θ)
    (t : ℝ≥0∞) : nonExplosionLaplaceWeight θ t ≤ 1 := by
  by_cases ht : t = ∞
  · simp [nonExplosionLaplaceWeight, ht]
  · rw [nonExplosionLaplaceWeight, ite_eq_right ht]
    apply ENNReal.ofReal_le_one.mpr
    rw [Real.exp_le_one_iff]
    have ht0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    nlinarith

/-- Each finite product factor in the `nonexpl` formula lies in `[0,1]` for
positive rate and positive Laplace parameter. -/
theorem nonExplosionLaplaceFactor_le_one (θ rate : ℝ)
    (hθ : 0 < θ) (hrate : 0 < rate) :
    0 ≤ ENNReal.ofReal ((1 + θ / rate)⁻¹) ∧
      ENNReal.ofReal ((1 + θ / rate)⁻¹) ≤ 1 := by
  have hbase : 1 < 1 + θ / rate := by
    have hquot : 0 < θ / rate := div_pos hθ hrate
    linarith
  have hInvNonneg : 0 ≤ (1 + θ / rate)⁻¹ := inv_nonneg.mpr (by linarith)
  have hInvLe : (1 + θ / rate)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbase.le
  exact ⟨by positivity, (ENNReal.ofReal_le_one.mpr hInvLe)⟩

/-- The finite product in the displayed non-explosion formula, with `n+1`
holding times `Z₀,…,Zₙ`. -/
noncomputable def nonExplosionFiniteLaplaceProduct {Ω S : Type*} (θ : ℝ) (rate : S → ℝ)
    (Z : ℕ → Ω → S) (n : ℕ) : Ω → ℝ≥0∞ :=
  fun ω => ∏ k ∈ Finset.range (n + 1),
    ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹)

/-- The cumulative holding time `T_{n+1}` in the source, as the sum of the
first `n+1` nonnegative holding times. -/
noncomputable def nonExplosionPartialTime {Ω : Type*}
    (holding : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), holding k ω

/-- The limiting explosion time, defined as the sum of all holding times. -/
noncomputable def nonExplosionTotalTime {Ω : Type*}
    (holding : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, nonExplosionPartialTime holding n ω

/-- The source cumulative times increase with the number of holding times. -/
theorem nonExplosionPartialTime_monotone {Ω : Type*}
    (holding : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    Monotone (fun n => nonExplosionPartialTime holding n ω) := by
  intro m n hmn
  unfold nonExplosionPartialTime
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (lt_of_lt_of_le hk' (Nat.add_le_add_right hmn 1))
  · intro k hk₁ hk₂
    positivity

/-- The partial holding-time sums converge to their increasing-limit time. -/
theorem nonExplosionPartialTime_tendsto_total {Ω : Type*}
    (holding : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    Filter.Tendsto (fun n => nonExplosionPartialTime holding n ω)
      Filter.atTop (nhds (nonExplosionTotalTime holding ω)) := by
  exact tendsto_atTop_iSup (nonExplosionPartialTime_monotone holding ω)

/-- The pointwise Laplace weights of the source partial times decrease to
the weight of their increasing-limit time. The infinite-time case is split
into an already-infinite finite prefix and finite prefixes diverging to top. -/
theorem nonExplosionLaplaceWeight_iInf_partialTime {Ω : Type*}
    (θ : ℝ) (hθ : 0 < θ) (holding : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    (⨅ n, nonExplosionLaplaceWeight θ (nonExplosionPartialTime holding n ω)) =
      nonExplosionLaplaceWeight θ (nonExplosionTotalTime holding ω) := by
  let t : ℕ → ℝ≥0∞ := fun n => nonExplosionPartialTime holding n ω
  have htMono : Monotone t := nonExplosionPartialTime_monotone holding ω
  have hWeightAnti : Antitone (fun n => nonExplosionLaplaceWeight θ (t n)) := by
    intro m n hmn
    exact nonExplosionLaplaceWeight_antitone θ hθ.le (htMono hmn)
  have htTendsto := nonExplosionPartialTime_tendsto_total holding ω
  by_cases htop : nonExplosionTotalTime holding ω = ∞
  · by_cases hSome : ∃ n, t n = ∞
    · obtain ⟨N, hN⟩ := hSome
      have hzero : (⨅ n, nonExplosionLaplaceWeight θ (t n)) = 0 := by
        apply le_antisymm
        · calc
            (⨅ n, nonExplosionLaplaceWeight θ (t n)) ≤
                nonExplosionLaplaceWeight θ (t N) := iInf_le_of_le N le_rfl
            _ = 0 := by simp [nonExplosionLaplaceWeight, hN]
        · exact bot_le
      simpa [nonExplosionLaplaceWeight, htop] using hzero
    · have hEachFinite : ∀ n, t n ≠ ∞ := fun n hn => hSome ⟨n, hn⟩
      have htTop : Filter.Tendsto t Filter.atTop (nhds ∞) := by
        rw [htop] at htTendsto
        simpa [t] using htTendsto
      have hRealTop : Filter.Tendsto (fun n => (t n).toReal) Filter.atTop Filter.atTop := by
        apply Filter.tendsto_atTop.mpr
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt b
        have hev := (ENNReal.tendsto_nhds_top_iff_nat.mp htTop) N
        filter_upwards [hev] with n hn
        have hlt : (N : ℝ≥0∞) < t n := hn
        have hltReal := (ENNReal.toReal_lt_toReal (by simp) (hEachFinite n)).2 hlt
        exact le_trans hN.le (le_of_lt (by simpa using hltReal))
      have hNegTop : Filter.Tendsto (fun n => -θ * (t n).toReal)
          Filter.atTop Filter.atBot := by
        apply Filter.tendsto_atBot.mpr
        intro b
        let c : ℝ := -b / θ + 1
        have hc : -θ * c ≤ b := by
          dsimp [c]
          have hθne : θ ≠ 0 := ne_of_gt hθ
          field_simp
          nlinarith
        have hev := hRealTop.eventually_ge_atTop c
        filter_upwards [hev] with n hn
        calc
          -θ * (t n).toReal ≤ -θ * c := by nlinarith [hn]
          _ ≤ b := hc
      have hExp : Filter.Tendsto
          (fun n => Real.exp (-θ * (t n).toReal)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hNegTop
      have hWeightZero : Filter.Tendsto
          (fun n => nonExplosionLaplaceWeight θ (t n)) Filter.atTop (nhds 0) := by
        have hOfReal : Filter.Tendsto
            (fun n => ENNReal.ofReal (Real.exp (-θ * (t n).toReal)))
            Filter.atTop (nhds (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp
        have hEq : (fun n => nonExplosionLaplaceWeight θ (t n)) =ᶠ[Filter.atTop]
            (fun n => ENNReal.ofReal (Real.exp (-θ * (t n).toReal))) := by
          filter_upwards with n
          simp [nonExplosionLaplaceWeight, hEachFinite n]
        simpa using hOfReal.congr' hEq.symm
      have hWeightIInf : Filter.Tendsto
          (fun n => nonExplosionLaplaceWeight θ (t n)) Filter.atTop
          (nhds (⨅ n, nonExplosionLaplaceWeight θ (t n))) :=
        tendsto_atTop_iInf hWeightAnti
      have hInfZero : (⨅ n, nonExplosionLaplaceWeight θ (t n)) = 0 :=
        tendsto_nhds_unique hWeightIInf hWeightZero
      simpa [nonExplosionLaplaceWeight, htop] using hInfZero
  · have hFiniteLimit := nonExplosionLaplaceWeight_tendsto_of_tendsto_finite
      Filter.atTop θ htop htTendsto
    have hWeightIInf : Filter.Tendsto
        (fun n => nonExplosionLaplaceWeight θ (t n)) Filter.atTop
        (nhds (⨅ n, nonExplosionLaplaceWeight θ (t n))) :=
      tendsto_atTop_iInf hWeightAnti
    exact tendsto_nhds_unique hWeightIInf hFiniteLimit

/-- MCT on complements: equal finite-stage integrals for two decreasing,
unit-bounded sequences imply equal integrals of their pointwise infima. -/
theorem equal_lintegral_iInf_of_equal_lintegrals_of_antitone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : ℕ → Ω → ℝ≥0∞)
    (hf_meas : ∀ n, Measurable (f n)) (hg_meas : ∀ n, Measurable (g n))
    (hf_anti : Antitone f) (hg_anti : Antitone g)
    (hf_le_one : ∀ n ω, f n ω ≤ 1) (hg_le_one : ∀ n ω, g n ω ≤ 1)
    (hfinite : ∀ n, ∫⁻ ω, f n ω ∂μ = ∫⁻ ω, g n ω ∂μ) :
    ∫⁻ ω, ⨅ n, f n ω ∂μ = ∫⁻ ω, ⨅ n, g n ω ∂μ := by
  let fComp : ℕ → Ω → ℝ≥0∞ := fun n ω => 1 - f n ω
  let gComp : ℕ → Ω → ℝ≥0∞ := fun n ω => 1 - g n ω
  have hfComp_meas (n : ℕ) : Measurable (fComp n) := by
    exact measurable_const.sub (hf_meas n)
  have hgComp_meas (n : ℕ) : Measurable (gComp n) := by
    exact measurable_const.sub (hg_meas n)
  have hfComp_mono : ∀ n ω, fComp n ω ≤ fComp (n + 1) ω := by
    intro n ω
    dsimp [fComp]
    exact tsub_le_tsub_left (hf_anti (Nat.le_succ n) ω) 1
  have hgComp_mono : ∀ n ω, gComp n ω ≤ gComp (n + 1) ω := by
    intro n ω
    dsimp [gComp]
    exact tsub_le_tsub_left (hg_anti (Nat.le_succ n) ω) 1
  have hIntF (n : ℕ) :
      ∫⁻ ω, fComp n ω ∂μ = 1 - ∫⁻ ω, f n ω ∂μ := by
    have hfin : ∫⁻ ω, f n ω ∂μ ≠ ∞ := by
      apply ne_of_lt
      calc
        ∫⁻ ω, f n ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun ω => hf_le_one n ω
        _ = 1 := by simp
        _ < ∞ := by simp
    have hsub := lintegral_sub (hf_meas n) hfin
      (ae_of_all _ (fun ω => hf_le_one n ω))
    simpa [fComp] using hsub
  have hIntG (n : ℕ) :
      ∫⁻ ω, gComp n ω ∂μ = 1 - ∫⁻ ω, g n ω ∂μ := by
    have hfin : ∫⁻ ω, g n ω ∂μ ≠ ∞ := by
      apply ne_of_lt
      calc
        ∫⁻ ω, g n ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun ω => hg_le_one n ω
        _ = 1 := by simp
        _ < ∞ := by simp
    have hsub := lintegral_sub (hg_meas n) hfin
      (ae_of_all _ (fun ω => hg_le_one n ω))
    simpa [gComp] using hsub
  have hComplementIntegrals : ∀ n,
      ∫⁻ ω, fComp n ω ∂μ = ∫⁻ ω, gComp n ω ∂μ := by
    intro n
    rw [hIntF, hIntG, hfinite]
  have hMCTF :
      ∫⁻ ω, ⨆ n, fComp n ω ∂μ = ⨆ n, ∫⁻ ω, fComp n ω ∂μ :=
    lintegral_iSup_ae hfComp_meas (fun n => ae_of_all _ (hfComp_mono n))
  have hMCTG :
      ∫⁻ ω, ⨆ n, gComp n ω ∂μ = ⨆ n, ∫⁻ ω, gComp n ω ∂μ :=
    lintegral_iSup_ae hgComp_meas (fun n => ae_of_all _ (hgComp_mono n))
  have hSup : (⨆ n, ∫⁻ ω, fComp n ω ∂μ) =
      ⨆ n, ∫⁻ ω, gComp n ω ∂μ := by
    congr 1
    funext n
    exact hComplementIntegrals n
  have hLimitF : (fun ω => ⨆ n, fComp n ω) = fun ω => 1 - ⨅ n, f n ω := by
    funext ω
    simp [fComp, ENNReal.sub_iInf]
  have hLimitG : (fun ω => ⨆ n, gComp n ω) = fun ω => 1 - ⨅ n, g n ω := by
    funext ω
    simp [gComp, ENNReal.sub_iInf]
  have hInfFfinite : (∫⁻ ω, ⨅ n, f n ω ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      ∫⁻ ω, ⨅ n, f n ω ∂μ ≤ ∫⁻ ω, f 0 ω ∂μ :=
        lintegral_mono fun ω => iInf_le_of_le 0 le_rfl
      _ ≤ 1 := by
        calc
          ∫⁻ ω, f 0 ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
            lintegral_mono fun ω => hf_le_one 0 ω
          _ = 1 := by simp
      _ < ∞ := by simp
  have hInfGfinite : (∫⁻ ω, ⨅ n, g n ω ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      ∫⁻ ω, ⨅ n, g n ω ∂μ ≤ ∫⁻ ω, g 0 ω ∂μ :=
        lintegral_mono fun ω => iInf_le_of_le 0 le_rfl
      _ ≤ 1 := by
        calc
          ∫⁻ ω, g 0 ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
            lintegral_mono fun ω => hg_le_one 0 ω
          _ = 1 := by simp
      _ < ∞ := by simp
  have hLastF := lintegral_sub (f := fun _ : Ω => (1 : ℝ≥0∞))
    (g := fun ω => ⨅ n, f n ω) (Measurable.iInf hf_meas) hInfFfinite
    (ae_of_all _ fun ω => (iInf_le_of_le 0 le_rfl).trans (hf_le_one 0 ω))
  have hLastG := lintegral_sub (f := fun _ : Ω => (1 : ℝ≥0∞))
    (g := fun ω => ⨅ n, g n ω) (Measurable.iInf hg_meas) hInfGfinite
    (ae_of_all _ fun ω => (iInf_le_of_le 0 le_rfl).trans (hg_le_one 0 ω))
  have hCompEq :
      ∫⁻ ω, 1 - (⨅ n, f n ω) ∂μ = ∫⁻ ω, 1 - (⨅ n, g n ω) ∂μ := by
    calc
      ∫⁻ ω, 1 - (⨅ n, f n ω) ∂μ = ⨆ n, ∫⁻ ω, fComp n ω ∂μ := by
        rw [← hLimitF, hMCTF]
      _ = ⨆ n, ∫⁻ ω, gComp n ω ∂μ := hSup
      _ = ∫⁻ ω, 1 - (⨅ n, g n ω) ∂μ := by
        rw [← hLimitG, ← hMCTG]
  rw [hLastF, hLastG] at hCompEq
  simp only [lintegral_const, measure_univ, one_mul] at hCompEq
  have hFle1 : (∫⁻ ω, ⨅ n, f n ω ∂μ) ≤ 1 := by
    calc
      ∫⁻ ω, ⨅ n, f n ω ∂μ ≤ ∫⁻ ω, f 0 ω ∂μ :=
        lintegral_mono fun ω => iInf_le_of_le 0 le_rfl
      _ ≤ 1 := by
        calc
          ∫⁻ ω, f 0 ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
            lintegral_mono fun ω => hf_le_one 0 ω
          _ = 1 := by simp
  have hGle1 : (∫⁻ ω, ⨅ n, g n ω ∂μ) ≤ 1 := by
    calc
      ∫⁻ ω, ⨅ n, g n ω ∂μ ≤ ∫⁻ ω, g 0 ω ∂μ :=
        lintegral_mono fun ω => iInf_le_of_le 0 le_rfl
      _ ≤ 1 := by
        calc
          ∫⁻ ω, g 0 ω ∂μ ≤ ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ :=
            lintegral_mono fun ω => hg_le_one 0 ω
          _ = 1 := by simp
  exact (ENNReal.sub_right_inj (by simp) hFle1 hGle1).mp hCompEq

/-- Source-facing `nonexpl` monotone-limit assembly. `T∞` is represented by
the supremum of the finite cumulative times, and the infinite product by the
infimum of the finite products. The finite conditional-transform calculation
supplies `hFinite`; the pointwise continuity bridge from the finite Laplace
weights to the weight at `T∞` is explicit as `hLaplaceLimit`. -/
theorem nonExplosion_laplaceTransform_from_finiteIdentities
    {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : ℝ) (hθ : 0 < θ) (rate : S → ℝ) (Z : ℕ → Ω → S)
    (hRate : ∀ z, 0 < rate z)
    (Tnext : ℕ → Ω → ℝ≥0∞)
    (hTmono : ∀ ω, Monotone (fun n => Tnext n ω))
    (hWeightMeas : ∀ n, Measurable
      (fun ω => nonExplosionLaplaceWeight θ (Tnext n ω)))
    (hProdMeas : ∀ n, Measurable (nonExplosionFiniteLaplaceProduct θ rate Z n))
    (hFiniteExpectation : ∀ n,
      ∫⁻ ω, nonExplosionLaplaceWeight θ (Tnext n ω) ∂μ =
        ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ)
    (hLaplaceLimit : ∀ ω,
      (⨅ n, nonExplosionLaplaceWeight θ (Tnext n ω)) =
        nonExplosionLaplaceWeight θ (⨆ n, Tnext n ω)) :
    ∫⁻ ω, nonExplosionLaplaceWeight θ (⨆ n, Tnext n ω) ∂μ =
      ∫⁻ ω, ⨅ n, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ := by
  have hWeightAnti : Antitone
      (fun n ω => nonExplosionLaplaceWeight θ (Tnext n ω)) := by
    intro m n hmn ω
    -- The source exponential weights decrease as cumulative time increases.
    exact nonExplosionLaplaceWeight_antitone θ (le_of_lt hθ) (hTmono ω hmn)
  have hWeightBound : ∀ n ω, nonExplosionLaplaceWeight θ (Tnext n ω) ≤ 1 :=
    fun n ω => nonExplosionLaplaceWeight_le_one θ (le_of_lt hθ) (Tnext n ω)
  have hFactorBound (k : ℕ) (ω : Ω) :
      ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) ≤ 1 :=
    (nonExplosionLaplaceFactor_le_one θ (rate (Z k ω)) hθ
      (hRate (Z k ω))).2
  have hProductBound : ∀ n ω,
      nonExplosionFiniteLaplaceProduct θ rate Z n ω ≤ 1 := by
    intro n ω
    unfold nonExplosionFiniteLaplaceProduct
    exact Finset.prod_le_one (fun k hk => hFactorBound k ω)
  have hProdAnti : Antitone (nonExplosionFiniteLaplaceProduct θ rate Z) := by
    apply antitone_nat_of_succ_le
    intro n ω
    rw [nonExplosionFiniteLaplaceProduct, nonExplosionFiniteLaplaceProduct,
      Finset.prod_range_succ]
    apply mul_le_of_le_one_right (by positivity)
    exact hFactorBound (n + 1) ω
  have h := equal_lintegral_iInf_of_equal_lintegrals_of_antitone μ
    (fun n ω => nonExplosionLaplaceWeight θ (Tnext n ω))
    (nonExplosionFiniteLaplaceProduct θ rate Z)
    hWeightMeas hProdMeas hWeightAnti hProdAnti
    hWeightBound hProductBound hFiniteExpectation
  have hLimitFun : (fun ω => nonExplosionLaplaceWeight θ (⨆ n, Tnext n ω)) =
      fun ω => ⨅ n, nonExplosionLaplaceWeight θ (Tnext n ω) := by
    funext ω
    exact (hLaplaceLimit ω).symm
  rw [hLimitFun]
  exact h

/-- The source assembly with `T_{n+1}` fixed to the actual sum of the first
`n+1` holding times. The pointwise limit identification is proved above;
the finite expectation identity is supplied by the preceding finite-history
calculation. -/
theorem nonExplosion_laplaceTransform_of_holdingTimeSums
    {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : ℝ) (hθ : 0 < θ) (rate : S → ℝ) (Z : ℕ → Ω → S)
    (holding : ℕ → Ω → ℝ≥0∞)
    (hRate : ∀ z, 0 < rate z)
    (hWeightMeas : ∀ n, Measurable
      (fun ω => nonExplosionLaplaceWeight θ (nonExplosionPartialTime holding n ω)))
    (hProdMeas : ∀ n, Measurable (nonExplosionFiniteLaplaceProduct θ rate Z n))
    (hFiniteExpectation : ∀ n,
      ∫⁻ ω, nonExplosionLaplaceWeight θ (nonExplosionPartialTime holding n ω) ∂μ =
        ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ) :
    ∫⁻ ω, nonExplosionLaplaceWeight θ (nonExplosionTotalTime holding ω) ∂μ =
      ∫⁻ ω, ⨅ n, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ := by
  have hTmono : ∀ ω, Monotone (fun n => nonExplosionPartialTime holding n ω) :=
    fun ω => nonExplosionPartialTime_monotone holding ω
  have hLaplaceLimit : ∀ ω,
      (⨅ n, nonExplosionLaplaceWeight θ (nonExplosionPartialTime holding n ω)) =
        nonExplosionLaplaceWeight θ (nonExplosionTotalTime holding ω) :=
    fun ω => nonExplosionLaplaceWeight_iInf_partialTime θ hθ holding ω
  have h := nonExplosion_laplaceTransform_from_finiteIdentities
    μ θ hθ rate Z hRate (fun n ω => nonExplosionPartialTime holding n ω)
    hTmono hWeightMeas hProdMeas hFiniteExpectation hLaplaceLimit
  simpa [nonExplosionTotalTime] using h

end ProSto.Poisson
