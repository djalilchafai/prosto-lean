import ProSto.Poisson.WeibullRenewalClock

/-! A count-only Markov transition at a fixed observation time fails for
a Weibull renewal process with shape different from one. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- A finite observation of the count path. The values at u and v locate the
first jump in (u,v], and the last observation says that the second is pending. -/
def weibullOneJumpHistory {Ω : Type*} (W : ℕ → Ω → ℝ) (u v T : ℝ) : Set Ω :=
  {ω | sourcePoissonCount (fun i => W i ω) u=0 ∧
    sourcePoissonCount (fun i => W i ω) v=1 ∧ sourcePoissonCount (fun i => W i ω) T=1}

/-- Even allowing the transition kernel to depend on time, no probability p
for the one-to-one transition from time three to four fits all histories. -/
theorem weibull_count_not_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (W i))
    (hi : iIndepFun W P) (c k : ℝ) (hc : 0<c) (hk : 0<k) (hneq : k≠1)
    (ht : ∀ i t, 0≤t → P.real {ω | t<W i ω} = weibullSurvival c k t) :
    ¬ ∃ p : ℝ, 0≤p ∧ ∀ u v : ℝ, 0≤u → u<v → v≤3 →
      P.real (weibullOneJumpHistory W u v 3 ∩ {ω | sourcePoissonCount (fun i => W i ω) 4=1}) =
        p * P.real (weibullOneJumpHistory W u v 3) := by
  rintro ⟨p,hp,markov⟩
  let S := weibullSurvival c k
  let H := weibullOneJumpHistory W
  let A := fun u v : ℝ => W 0 ⁻¹' Ioc u v
  let B := fun t : ℝ => W 1 ⁻¹' Ioi t
  have good := weibull_clock_good_ae P W hm hi c k hk ht
  have rect (u v t : ℝ) (h : 0≤t) : P.real (A u v ∩ B t)= P.real (A u v) * S t := by
    have he := indepFun_iff_measure_inter_preimage_eq_mul.mp (hi.indepFun (i:=0) (j:=1) (by decide))
      (Ioc u v) (Ioi t) measurableSet_Ioc measurableSet_Ioi
    calc
      _ = P.real (A u v)*P.real (B t) := by
        simpa only [A,B,measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal he
      _ = _ := congrArg (P.real (A u v)*·) (ht 1 t h)
  have posA (u v : ℝ) (hu : 0≤u) (huv : u<v) : 0<P.real (A u v) := by
    have he : A u v = {ω | u<W 0 ω} \ {ω | v<W 0 ω} := by
      ext ω
      simp [A,not_lt]
    rw [he,measureReal_sdiff (μ:=P) (s₁:={ω | u<W 0 ω}) (s₂:={ω | v<W 0 ω}) (fun _ h => huv.trans h) (measurableSet_lt measurable_const (hm 0)) (measure_ne_top _ _),
      ht _ _ hu,ht _ _ (hu.trans huv.le)]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (Real.rpow_lt_rpow hu huv hk) (neg_lt_zero.mpr hc)))
  have hevent (u v T : ℝ) (hu : 0≤u) (huv : u<v) (hv : v≤T) :
      H u v T =ᵐ[P] A u v ∩ {ω | T < W 0 ω + W 1 ω} := by
    filter_upwards [good] with ω hω
    apply propext
    change (_ ∧ _ ∧ _) ↔ (u<W 0 ω ∧ W 0 ω≤v) ∧ T<W 0 ω+W 1 ω
    rw [sourcePoissonCount_eq_iff_bracket _ u hu hω.1 hω.2,
      sourcePoissonCount_eq_iff_bracket _ v (hu.trans huv.le) hω.1 hω.2,
      sourcePoissonCount_eq_iff_bracket _ T ((hu.trans huv.le).trans hv) hω.1 hω.2]
    simp only [sourcePoissonArrival, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    constructor <;> rintro h <;> grind
  have bounds (u v T : ℝ) (hu : 0≤u) (huv : u<v) (hv : v≤T) :
      P.real (A u v)*S (T-u) ≤ P.real (H u v T) ∧
      P.real (H u v T) ≤ P.real (A u v)*S (T-v) := by
    rw [measureReal_congr (hevent u v T hu huv hv),
      ← rect _ _ _ (by linarith : 0≤T-u), ← rect _ _ _ (by linarith : 0≤T-v)]
    constructor
    · apply measureReal_mono (h₂:=measure_ne_top _ _)
      rintro ω ⟨hA,hB⟩
      exact ⟨hA,by have hl : u<W 0 ω := hA.1; change T-u<W 1 ω at hB; change T<W 0 ω+W 1 ω; linarith⟩
    · apply measureReal_mono (h₂:=measure_ne_top _ _)
      rintro ω ⟨hA,hT⟩
      exact ⟨hA,by have hr : W 0 ω≤v := hA.2; change T<W 0 ω+W 1 ω at hT; change T-v<W 1 ω; linarith⟩
  have conditional (u v : ℝ) (hu : 0≤u) (huv : u<v) (hv : v≤3) :
      P.real (H u v 4)=p*P.real (H u v 3) := by
    rw [← markov u v hu huv hv]
    apply measureReal_congr
    filter_upwards [hevent u v 3 hu huv hv,hevent u v 4 hu huv (by linarith),good] with ω h3 h4 hω
    apply propext
    replace h3 := Iff.of_eq h3
    replace h4 := Iff.of_eq h4
    change (_ ∧ _ ∧ _) ↔ _ at h3 h4
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
    constructor
    · rintro ⟨hu',hv',h4'⟩
      obtain ⟨hA,hT⟩ := h4.mp ⟨hu',hv',h4'⟩
      exact ⟨h3.mpr ⟨hA,by change 4<W 0 ω+W 1 ω at hT; change 3<W 0 ω+W 1 ω; linarith⟩,h4'⟩
    · rintro ⟨⟨hu',hv',_⟩,h4'⟩
      exact ⟨hu',hv',h4'⟩
  have limits (u : ℝ) (hu : 0≤u) (hlt : u<3) : S (4-u)=p*S (3-u) := by
    have sq (v : ℝ) (huv : u<v) (hv : v≤3) :
        S (4-u)≤p*S (3-v) ∧ p*S (3-u)≤S (4-v) := by
      obtain ⟨lo3,hi3⟩ := bounds u v 3 hu huv hv
      obtain ⟨lo4,hi4⟩ := bounds u v 4 hu huv (by linarith)
      rw [conditional u v hu huv hv] at lo4 hi4
      constructor
      · exact (le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left hi3 hp] :
            P.real (A u v)*S (4-u) ≤ P.real (A u v)*(p*S (3-v))) (posA u v hu huv))
      · exact (le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left lo3 hp] :
            P.real (A u v)*(p*S (3-u)) ≤ P.real (A u v)*S (4-v)) (posA u v hu huv))
    let v := fun n : ℕ => u + 1/((n:ℝ)+1)
    have tend : Tendsto v atTop (𝓝 u) := by
      simpa [v] using (tendsto_const_nhds (x:=u)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have ev := (tend.eventually_lt_const hlt).mono fun n hn => sq (v n) (by dsimp [v]; exact lt_add_of_pos_right _ (by positivity)) hn.le
    have cont (T : ℝ) : Tendsto (fun n => S (T-v n)) atTop (𝓝 (S (T-u))) := by
      have : Continuous (weibullSurvival c k) := by
        unfold weibullSurvival
        exact Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hk.le))
      exact this.continuousAt.tendsto.comp (tendsto_const_nhds.sub tend)
    exact le_antisymm (ge_of_tendsto (tendsto_const_nhds.mul (cont 3)) (ev.mono fun n hn => hn.1))
      (ge_of_tendsto (cont 4) (ev.mono fun n hn => hn.2))
  have e1 := limits 1 (by norm_num) (by norm_num)
  have e2 := limits 2 (by norm_num) (by norm_num)
  norm_num at e1 e2
  have ratio (a : ℝ) (he : S (a+1)=p*S a) : S (a+1)/S a=p :=
    (div_eq_iff (Real.exp_pos _).ne').mpr he
  have a1 := ratio 1 (by norm_num; exact e2)
  have a2 := ratio 2 (by norm_num; exact e1)
  have diff := weibull_residual_age c k 1 hc hk (by norm_num)
  rcases lt_or_gt_of_ne hneq with h|h
  · have h' := diff.2.1 h (show (1:ℝ)∈Ioi 0 by norm_num) (show (2:ℝ)∈Ioi 0 by norm_num) (by norm_num)
    exact (ne_of_lt h') (a1.trans a2.symm)
  · have h' := diff.1 h (show (1:ℝ)∈Ioi 0 by norm_num) (show (2:ℝ)∈Ioi 0 by norm_num) (by norm_num)
    exact (ne_of_lt h') (a2.trans a1.symm)

end ProSto.Poisson
